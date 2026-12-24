import Papers.WP.Proof.RandomGeometry.V5BCNative.LocalWeakFromIntermediate
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.MesoscopicProjectedTV

/-! The finite projected branch of Theorem 21.1 uses the same bounded
local GHP tests and the original mesoscopic coupling. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal MatrixGroups UpperHalfPlane

universe u v w

namespace WP.V5.MeasuredGeometry

open CompactProper CompactGlobal WP.V5.Local.Statements WP.V5.Local.QuotientClassBorel
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof

/-- Agreement in event TV on each measured ball transports a whole
local GHP weak limit. The proof only evaluates the same ambient balls
and the bounded local tests, including non-length prelimit metrics. -/
theorem proper_law_tendsto_of_measured_ball_tv
    (U V : ℕ → ProbabilityMeasure ProperGHP) (ν : ProbabilityMeasure ProperGHP)
    (hWeak : Tendsto V atTop (𝓝 ν))
    (hTV : ∀ r : ℕ, 0 < r → Tendsto (fun n => totalVariationDistance
      ((U n).map (fun x => measuredBall x (r : ℝ≥0))).toMeasure
      ((V n).map (fun x => measuredBall x (r : ℝ≥0))).toMeasure) atTop (𝓝 0)) :
    Tendsto U atTop (𝓝 ν) := by
  let _ : MetricSpace ProperGHP := properClassMetric
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro G hBound ⟨L,hLip⟩
  let gb : BoundedContinuousFunction ProperGHP ℝ := ⟨⟨G,hLip.continuous⟩,hBound⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hExp : Tendsto (fun r : ℕ => (L : ℝ) * Real.exp (-((r+1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    simpa only [mul_zero,Function.comp_def] using he.const_mul (L : ℝ)
  obtain ⟨j,hj⟩ := (hExp.eventually (gt_mem_nhds (show 0 < ε/8 by positivity))).exists
  let r := j+1
  let B (x : ProperGHP) := measuredBall x (r : ℝ≥0)
  let T := compactToProperClass ∘ B
  have hB : Measurable B := measurable_properClosedBall _
  have hT : Measurable T := measurable_compactToProperClass.comp hB
  let F : BoundedContinuousFunction CompactGHP ℝ :=
    gb.compContinuous ⟨compactToProperClass,continuous_compactToProperClass⟩
  have hF (x : CompactGHP) : |F x| ≤ ‖gb‖ := by
    change |gb (compactToProperClass x)| ≤ ‖gb‖
    simpa only [Real.norm_eq_abs] using gb.norm_coe_le_norm (compactToProperClass x)
  have hTail (x : ProperGHP) : dist x (T x) ≤ Real.exp (-(r : ℝ)) := by
    refine Quot.inductionOn x ?_
    intro X
    change localGHPDistance (toProperGHP X) (compactToProperClass (measuredBall (toProperGHP X) (r : ℝ≥0))) ≤ _
    rw [measuredBall_mk_proved]
    change localGHPDistance (toProperGHP X) (compactToProperClass (toCompactGHP (X.closedBall (r : ℝ≥0)))) ≤ _
    rw [compactToProperClass_mk]
    exact (ProperZero.properGHP_representative_inf_eq X (X.closedBall (r : ℝ≥0)).toProper).trans_le
      (by simpa only [NNReal.coe_natCast] using (ProperTruncation.localGHP_ball_truncation_proved X (r : ℝ≥0)).1)
  have hTrunc (p : ProbabilityMeasure ProperGHP) :
      |(∫ q, G (T q) ∂p.toMeasure) - ∫ q, G q ∂p.toMeasure| ≤
        (L : ℝ) * Real.exp (-(r : ℝ)) := by
    have h := WP.Probability.ExpectedDistanceStability.integral_lipschitz_difference_bound
      p.toMeasure id T measurable_id.aemeasurable hT.aemeasurable
      (fun _ => Real.exp (-(r : ℝ))) (integrable_const _) hTail G hBound L hLip
    simpa only [id_eq,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using h
  have hEval (p : ProbabilityMeasure ProperGHP) :
      (∫ q, F q ∂(p.map B).toMeasure) = ∫ q, G (T q) ∂p.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map hB.aemeasurable F.continuous.aestronglyMeasurable]
    rfl
  have hErr := ((hTV r (Nat.succ_pos j)).const_mul (2*‖gb‖)).eventually
    (gt_mem_nhds (show (2*‖gb‖)*0 < ε/4 by simpa only [mul_zero] using (show 0 < ε/4 by positivity)))
  have hV := (Metric.tendsto_nhds.mp
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak) gb)) (ε/2) (by positivity)
  filter_upwards [hErr,hV] with n hErrn hVn
  let a := ∫ q, G q ∂(U n).toMeasure
  let b := ∫ q, G (T q) ∂(U n).toMeasure
  let c := ∫ q, G (T q) ∂(V n).toMeasure
  let d := ∫ q, G q ∂(V n).toMeasure
  let e := ∫ q, G q ∂ν.toMeasure
  change dist a e < ε
  rw [Real.dist_eq]
  have hab : |a-b| < ε/8 := (abs_sub_comm a b) ▸ (hTrunc (U n)).trans_lt hj
  have hcd : |c-d| < ε/8 := (hTrunc (V n)).trans_lt hj
  have hbc : |b-c| < ε/4 := by
    rw [show b = _ from (hEval (U n)).symm,show c = _ from (hEval (V n)).symm]
    exact (abs_integral_sub_le_two_mul_tv _ _ F F.continuous.measurable _ (norm_nonneg _) hF).trans_lt hErrn
  have hde : |d-e| < ε/2 := by
    change dist d e < ε/2 at hVn
    simpa only [Real.dist_eq] using hVn
  have h₁ := abs_sub_le a b e
  have h₂ := abs_sub_le b c e
  have h₃ := abs_sub_le c d e
  linarith only [h₁,h₂,h₃,hab,hbc,hcd,hde]

end WP.V5.MeasuredGeometry

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGluing RootPrefixGeometry WP.V5.Brownian.BC.Geometry
open FiniteUniformRootMark FiniteWPAreaLaw InfiniteAreaClassLaw InfiniteGraftBorel
open QInfiniteRealization GraftRealizationProposal RootSourceAttachment
open WP.V5.MeasuredGeometry WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof WP.V5.Local.WindowProjective WP.V5.Stage1
open WP.Probability.SpineClassicalProposal
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian.AnalyticClosure

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H} {hc : CompleteAmbient M}

/-- The native infinite projected limit transports to the same WP
sphere law at every original mesoscopic distance and area scale. -/
theorem actual_finite_projected_mesoscopic_weak_of_native_weak :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (_C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = σ * BB ⟨t.val,t.property.1⟩ ω) →
        ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
        Tendsto (fun n => L n / Real.sqrt (Real.sqrt ((n+2 : ℕ) : ℝ))) atTop (𝓝 0) →
        ∀ (ν : ProbabilityMeasure ProperGHP)
          (hNative : ∀ n, IsProbabilityMeasure
            (nativeScaledProjectedProperLaw A S (L n)⁻¹ (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal)),
        let V (n : ℕ) : ProbabilityMeasure ProperGHP :=
          ⟨nativeScaledProjectedProperLaw A S (L n)⁻¹
            (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,hNative n⟩
        let U (n : ℕ) : ProbabilityMeasure ProperGHP :=
          ⟨finiteScaledProjectedProperLaw F (n+1) (L n)⁻¹
            (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,
            finiteScaledProjectedProperLaw_probability F (n+1) (by omega) _ _ _⟩
        Tendsto V atTop (𝓝 ν) → Tendsto U atTop (𝓝 ν) := by
  obtain ⟨σ,hσ,hCouple⟩ := actual_mesoscopic_projected_joint_window_tv
    (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨σ,hσ,?_⟩
  intro C F A B hs W D S ΩB _ νB _ BB hBB Z hZ hPath L hL hLim hSub ν hNative V U hV
  apply proper_law_tendsto_of_measured_ball_tv U V ν hV
  intro r hr
  let R : ℝ≥0 := r
  let f (x : ProperGHP) (_ : Unit) := measuredBall x R
  have hf : Measurable f := Measurable.of_eval (fun _ => measurable_properClosedBall R)
  let g (u : Unit → CompactGHP) := u ()
  have hg : Measurable g := measurable_pi_apply ()
  have hJoint := hCouple C F A B hs W D S ΩB νB BB hBB Z hZ hPath L hL hLim hSub
    R Unit (fun _ => R) (fun _ => le_rfl)
  apply squeeze_zero (fun _ => totalVariationDistance_nonneg _ _) ?_ hJoint
  intro n
  let _ : IsProbabilityMeasure ((U n).toMeasure.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ((V n).toMeasure.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have h := event_tv_map_le ((U n).toMeasure.map f) ((V n).toMeasure.map f) g hg
  rw [Measure.map_map hg hf,Measure.map_map hg hf] at h
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
  exact h

end WP.V5.Brownian.BC.WPQStarClassCoupling
