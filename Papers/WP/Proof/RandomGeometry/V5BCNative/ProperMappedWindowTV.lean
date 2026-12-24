import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteMesoscopicProjectedLimit
import Papers.WP.Proof.Geometry.ProperGHPForgetGP

/-! Transport a mapped proper measured law using the original compact
window couplings and the exponential radial integral. -/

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

/-- One can forget part of the measured observation continuously after
the physical window coupling. The distance from a proper space to its
original compact ball is controlled by the same exponential tail. -/
theorem proper_law_map_tendsto_of_measured_ball_tv
    {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (U V : ℕ → ProbabilityMeasure ProperGHP) (ν : ProbabilityMeasure S)
    (f : ProperGHP → S)
    (hTV : ∀ r : ℕ, 0 < r → Tendsto (fun n => totalVariationDistance
      ((U n).map (fun x => measuredBall x (r : ℝ≥0))).toMeasure
      ((V n).map (fun x => measuredBall x (r : ℝ≥0))).toMeasure) atTop (𝓝 0)) :
    let _ : MetricSpace ProperGHP := properClassMetric
    LipschitzWith 1 f →
    Tendsto (fun n => (V n).map f) atTop (𝓝 ν) →
      Tendsto (fun n => (U n).map f) atTop (𝓝 ν) := by
  dsimp only
  let _ : MetricSpace ProperGHP := properClassMetric
  intro hf hWeak
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro G₀ hBound₀ ⟨L,hLip₀⟩
  let gb₀ : BoundedContinuousFunction S ℝ := ⟨⟨G₀,hLip₀.continuous⟩,hBound₀⟩
  let G := G₀ ∘ f
  let gb : BoundedContinuousFunction ProperGHP ℝ := gb₀.compContinuous ⟨f,hf.continuous⟩
  have hBound : ∃ C, ∀ x y : ProperGHP, dist (G x) (G y) ≤ C := by
    obtain ⟨C,hC⟩ := hBound₀
    exact ⟨C,fun x y => hC (f x) (f y)⟩
  have hLip : LipschitzWith L G := by simpa only [mul_one] using hLip₀.comp hf
  have hInt (p : ProbabilityMeasure ProperGHP) :
      (∫ x, G₀ x ∂(p.map f).toMeasure) = ∫ x, G x ∂p.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map hf.continuous.measurable.aemeasurable
      hLip₀.continuous.aestronglyMeasurable]
    rfl
  simp_rw [hInt]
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
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak) gb₀)) (ε/2) (by positivity)
  filter_upwards [hErr,hV] with n hErrn hVn
  let a := ∫ q, G q ∂(U n).toMeasure
  let b := ∫ q, G (T q) ∂(U n).toMeasure
  let c := ∫ q, G (T q) ∂(V n).toMeasure
  let d := ∫ q, G q ∂(V n).toMeasure
  let e := ∫ q, G₀ q ∂ν.toMeasure
  change dist a e < ε
  rw [Real.dist_eq]
  have hab : |a-b| < ε/8 := (abs_sub_comm a b) ▸ (hTrunc (U n)).trans_lt hj
  have hcd : |c-d| < ε/8 := (hTrunc (V n)).trans_lt hj
  have hbc : |b-c| < ε/4 := by
    rw [show b = _ from (hEval (U n)).symm,show c = _ from (hEval (V n)).symm]
    exact (abs_integral_sub_le_two_mul_tv _ _ F F.continuous.measurable _ (norm_nonneg _) hF).trans_lt hErrn
  have hde : |d-e| < ε/2 := by
    change dist (∫ q, G₀ q ∂((V n).map f).toMeasure) e < ε/2 at hVn
    rw [hInt,Real.dist_eq] at hVn
    exact hVn
  have h₁ := abs_sub_le a b e
  have h₂ := abs_sub_le b c e
  have h₃ := abs_sub_le c d e
  linarith only [h₁,h₂,h₃,hab,hbc,hcd,hde]

end WP.V5.MeasuredGeometry
