import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.IntermediateProjectedTV
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualMarkedIntermediateWeakLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.IntermediateTangentTV
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.LocalizedSourceCoupling
import Papers.WP.Proof.RandomGeometry.V5BCNative.LocalWeakFromIntermediate
import Papers.WP.Proof.Local.FullWindowProjective.TVLimits

/-! The projected infinite branch of Theorem 21.1 on the original q-star
and Brownian-plane laws. The actual finite source and the classical
measured tangent source hypotheses are kept visible in the statement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal MatrixGroups UpperHalfPlane unitInterval

attribute [local instance] WP.V5.Local.DoubleSurface.compactGHP_secondCountable_proved

universe u v w
namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGluing RootPrefixGeometry WP.V5.Brownian.BC.Geometry
open PhysicalLabelCutoff FiniteWPAreaLaw InfiniteAreaClassLaw InfiniteGraftBorel
open QInfiniteRealization GraftRealizationProposal RootSourceAttachment
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper WP.V5.MeasuredGeometry.CompactGlobal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.QuotientClassBorel
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof WP.V5.Local.WindowProjective WP.V5.Stage1
open WP.Probability.SpineClassicalProposal
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open WP.V5.MeasuredGeometry.CompactBallRestriction

private theorem constant_joint_window_weak_at_zero
    (R : ℝ≥0) (V : ℕ → ProbabilityMeasure ProperGHP) (ν : ProbabilityMeasure ProperGHP)
    (h : Tendsto (fun n => (V n).map (fun (q : ProperGHP) (_ : ℕ) => measuredBall q R))
      atTop (𝓝 (ν.map (fun (q : ProperGHP) (_ : ℕ) => measuredBall q R)))) :
    Tendsto (fun n => (V n).map (fun q => measuredBall q R)) atTop
      (𝓝 (ν.map (fun q => measuredBall q R))) := by
  let ev (d : ℕ → CompactGHP) := d 0
  have hEv : Continuous ev := continuous_apply 0
  have hM : Measurable (fun (q : ProperGHP) (_ : ℕ) => measuredBall q R) :=
    Measurable.of_eval fun _ => measurable_properClosedBall R
  have hC (p : ProbabilityMeasure ProperGHP) :
      (p.map (fun (q : ProperGHP) (_ : ℕ) => measuredBall q R)).map ev =
        p.map (fun q => measuredBall q R) := by
    apply Subtype.ext
    change ((p.map (fun (q : ProperGHP) (_ : ℕ) => measuredBall q R)).map ev).toMeasure =
      (p.map (fun q => measuredBall q R)).toMeasure
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,Measure.map_map hEv.measurable hM]
    rfl
  simpa only [hC,Function.comp_def] using
    (ProbabilityMeasure.continuous_map hEv).continuousAt.tendsto.comp h

/-- The ordinary CLG event on the genuine joint law of the two source
paths. The event contains the two separate published localization
formulae and the original lifetime/label agreement. -/
def CLGLocalizedPathPair
    (μS : Measure LifetimeLabelPaths) (μP : Measure NonnegativeProperPlanePaths)
    (r Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)) (ε : ℝ≥0) : Prop :=
  let T := (Λ : ℝ)^4
  let e (ω : LifetimeLabelPaths × NonnegativeProperPlanePaths) := dilatedPath T ((Λ : ℝ)^2) ω.1.1
  let z (ω : LifetimeLabelPaths × NonnegativeProperPlanePaths) := dilatedPath T Λ ω.1.2
  let X (ω : LifetimeLabelPaths × NonnegativeProperPlanePaths) := ω.2.val.val.1
  let Z (ω : LifetimeLabelPaths × NonnegativeProperPlanePaths) := ω.2.val.val.2
  ∃ (Q : Measure (LifetimeLabelPaths × NonnegativeProperPlanePaths)),
    IsProbabilityMeasure Q ∧ Q.map Prod.fst = μS ∧ Q.map Prod.snd = μP ∧
    ∃ (A B : ℝ) (_hA : 0 ≤ A) (_hAB : A < B) (_hB : B ≤ T),
      1 - (ε : ℝ≥0∞) ≤ Q {ω |
        (∀ u ∈ Icc 0 T, 0 ≤ e ω u) ∧ X ω 0 = 0 ∧
        (∀ u ∈ finiteEndWindows T A B, e ω u = X ω (tangentTime T A u)) ∧
        sInf (e ω '' Icc A B) = sInf (X ω '' (Iic (B-T) ∪ Ici A)) ∧
        (∀ u ∈ finiteEndWindows T A B, z ω u = Z ω (tangentTime T A u)) ∧
        CLGChainLocalization T (pow_pos hΛ 4).le r A B (e ω) (z ω) (X ω) (Z ω)}

private theorem actual_tangent_ball_coupling_of_CLG_path_pair
    (μS : Measure LifetimeLabelPaths) (μP : Measure NonnegativeProperPlanePaths)
    (r Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)) (ε : ℝ≥0)
    (h : CLGLocalizedPathPair μS μP r Λ hΛ ε) :
    ∃ Q : Measure (ProperGHP × ProperGHP), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = μS.map (fun w => toProperGHP (scaledUnitSphere Λ hΛ w)) ∧
      Q.map Prod.snd = μP.map (fun w => toProperGHP (labelledPlane w.val)) ∧
      1 - (ε : ℝ≥0∞) ≤ Q {xy | measuredBall xy.1 r = measuredBall xy.2 r} := by
  obtain ⟨P,hP,hS,hPlane,A,B,hA,hAB,hB,hMass⟩ := h
  let _ : IsProbabilityMeasure P := hP
  obtain ⟨Q,hQ,hQ₁,hQ₂,hEvent⟩ := natural_brownian_tangent_proper_joint_balls_of_localization
    P μS μP Prod.fst Prod.snd measurable_fst measurable_snd hS hPlane r Λ hΛ A B hA hAB hB
      _ ε hMass (fun _ hω => hω)
  refine ⟨Q,hQ,hQ₁,hQ₂,?_⟩
  exact (hEvent 1 (fun _ => r) (fun _ => le_rfl)).trans
    (measure_mono fun _ hω => hω 0)


/-- The measured tangent coupling (Y.14) at its original radius and scale.
The ordinary CLG path matching and two individual localization formulas
supply the geometric event. The pairing of quotient points and preservation
of the full restricted area follow by the endpoint time translations. -/
theorem actual_measured_brownian_tangent_of_CLG_source
    (μS : ProbabilityMeasure LifetimeLabelPaths)
    (μP : ProbabilityMeasure NonnegativeProperPlanePaths)
    (hSource : ∀ (r : ℝ≥0), 0 < r → ∀ (ε : ℝ≥0), 0 < ε →
      ∃ Λ₀ : ℝ≥0, 0 < Λ₀ ∧ ∀ (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)), Λ₀ ≤ Λ →
        CLGLocalizedPathPair μS.toMeasure μP.toMeasure r Λ hΛ ε) :
    ∀ (r : ℝ≥0), 0 < r → ∀ (ε : ℝ≥0), 0 < ε →
      ∃ Λ₀ : ℝ≥0, 0 < Λ₀ ∧ ∀ (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)), Λ₀ ≤ Λ →
        ∃ Q : Measure (ProperGHP × ProperGHP), IsProbabilityMeasure Q ∧
          Q.map Prod.fst = μS.toMeasure.map (fun w => toProperGHP (scaledUnitSphere Λ hΛ w)) ∧
          Q.map Prod.snd = μP.toMeasure.map (fun w => toProperGHP (labelledPlane w.val)) ∧
          1 - (ε : ℝ≥0∞) ≤ Q {xy | measuredBall xy.1 r = measuredBall xy.2 r} := by
  intro r hr ε hε
  obtain ⟨Λ₀,hΛ₀,hΛ⟩ := hSource r hr ε hε
  exact ⟨Λ₀,hΛ₀,fun Λ hΛ' hlarge => actual_tangent_ball_coupling_of_CLG_path_pair
    μS.toMeasure μP.toMeasure r Λ hΛ' ε (hΛ Λ hΛ' hlarge)⟩

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {M : AmbientRealization H} {hc : CompleteAmbient M}

/-- The fixed-alpha comparison of the original finite WP, q-star and CLG
proper laws, with a common choice of good scales for all the observation
radii. The same ball laws give the two explicit exponential test tails. -/
theorem actual_projected_plane_window_tests_of_finite_law_and_tangent_coupling :
    ∃ spineScale : ℝ, 0 < spineScale ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = spineScale * BB ⟨t.val,t.property.1⟩ ω) →
        ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
        ∀ (μS : ProbabilityMeasure LifetimeLabelPaths) (μP : ProbabilityMeasure NonnegativeProperPlanePaths),
        let S₀ := μS.prod (⟨volume,inferInstance⟩ : ProbabilityMeasure I)
        let P₀ := S₀.toMeasure.prod contourMarkLaw
        (∀ᵐ w ∂S₀.toMeasure,
          RootGeodesic (originalMeasuredSphereLimitAt 1 zero_lt_one w.1 w.2).toPointedMeasured) →
        (∀ n, P₀.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
          empiricalUnitSphereAt w.1.1 0 w.2 n) =
            P₀.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
              empiricalUnitSphereAt w.1.1 w.1.2 w.2 n)) →
        (∀ (r : ℝ≥0) (hr : 0 < r) (ε : ℝ≥0), 0 < ε →
          ∃ τ : ℝ≥0, 0 < τ ∧ ∀ α : ℝ≥0, ∀ hα : 0 < α, α < τ →
            let tangentScale := ((r : ℝ) / α * cWP).toNNReal
            let hTangentScale : 0 < (tangentScale : ℝ) := Real.toNNReal_pos.mpr
              (mul_pos (div_pos (by exact_mod_cast hr) hα) actual_cWP_pos)
            CLGLocalizedPathPair μS.toMeasure μP.toMeasure r tangentScale hTangentScale ε) →
        Tendsto (fun k : ℕ => finiteMarkedNormalizedCompactLaw F (k+1) (by omega)) atTop
          (𝓝 (S₀.map (fun p => toCompactGHP (originalMeasuredSphereLimitAt cWP actual_cWP_pos p.1 p.2)))) →
        ∃ (hLift : NativeSeedLiftExists A) (hProb : ∀ n, IsProbabilityMeasure
          (nativeScaledProjectedProperLawOfExistence A hLift S (L n)⁻¹
            (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal)),
        let law (n : ℕ) : ProbabilityMeasure ProperGHP :=
          ⟨nativeScaledProjectedProperLawOfExistence A hLift S (L n)⁻¹
            (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,hProb n⟩
        let planeLaw : ProbabilityMeasure ProperGHP := μP.map (fun w => toProperGHP (labelledPlane w.val))
        ∃ K : ℝ, 0 < K ∧
          (∀ (R : ℝ≥0), 0 < R → ∀ (radii : ℕ → ℝ≥0), (∀ i, 0 < radii i) →
            (∀ i, radii i ≤ R) →
            let J (q : ProperGHP) (i : ℕ) := measuredBall q (radii i)
            Tendsto (fun n => (law n).map J) atTop (𝓝 (planeLaw.map J)) ∧
            ∃ (α : ℕ → ℝ≥0) (η : ℕ → ℝ), (∀ j, 0 < α j) ∧ StrictAnti α ∧
              Tendsto α atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
              ∀ (j : ℕ) (G : BoundedContinuousFunction (ℕ → CompactGHP) ℝ)
                (a b : ℝ), a ≤ b → (∀ q, a ≤ G q ∧ G q ≤ b) →
                Filter.limsup (fun n =>
                  |(∫ q, G q ∂((law n).map J).toMeasure) -
                    ∫ q, G q ∂(planeLaw.map J).toMeasure|) atTop ≤
                  (b-a) * (K * twoThirds (2 * (α j : ℝ)) + η j)) ∧
          (∀ (R : ℝ≥0), 0 < R → ∀ (G : BoundedContinuousFunction ProperGHP ℝ),
            (let _ : MetricSpace ProperGHP := properClassMetric; LipschitzWith 1 G) →
            Filter.limsup (fun n =>
              |(∫ q, G q ∂(law n).toMeasure) - ∫ q, G q ∂planeLaw.toMeasure|) atTop ≤
              2 * Real.exp (-(R : ℝ))) ∧
          Tendsto law atTop (𝓝 planeLaw) := by
  obtain ⟨spineScale,hSpineScale,K,hK,hCouple⟩ := actual_intermediate_projected_joint_window_tv
    (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨spineScale,hSpineScale,?_⟩
  intro C F A B hs W D S ΩB _ νB _ BB hBB Z hZ hPath L hL hLim μS μP S₀ P₀ hGeo hMarks hTangent hWeak
  let U (R α : ℝ≥0) (_hR : 0 < R) (_hα : 0 < α) (n : ℕ) := actualIntermediateCompactLawAt F R α (L n) (hL n)
  have hFinite (R α : ℝ≥0) (hR : 0 < R) (hα : 0 < α) : ∀ᶠ n in atTop,
      ((U R α hR hα n).map compactToProperClass).toMeasure =
        finiteScaledProjectedProperLaw F (intermediateSize R α (L n) - 1)
          (L n)⁻¹ (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal :=
    actualIntermediateCompactLawAt_map_proper_eventually F R α hR hα L hL hLim
  have hEscape := actual_source_escape_of_any_positive_scale spineScale hSpineScale halfType S ΩB νB BB hBB Z hZ hPath
  have hProb n : IsProbabilityMeasure
      (nativeScaledProjectedProperLaw A S (L n)⁻¹ (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal) :=
    nativeScaledProjectedProperLaw_probability A S hEscape _ _ _
  refine ⟨native_seed_lifts_exist A,hProb,?_⟩
  let V (n : ℕ) : ProbabilityMeasure ProperGHP := ⟨_,hProb n⟩
  let ν := μP.map (fun w => toProperGHP (labelledPlane w.val))
  have hWindows :
    ∀ (R : ℝ≥0), 0 < R → ∀ (radii : ℕ → ℝ≥0), (∀ i, 0 < radii i) →
      (∀ i, radii i ≤ R) →
      let J (q : ProperGHP) (i : ℕ) := measuredBall q (radii i)
      Tendsto (fun n => (V n).map J) atTop (𝓝 (ν.map J)) ∧
      ∃ (α : ℕ → ℝ≥0) (η : ℕ → ℝ), (∀ j, 0 < α j) ∧ StrictAnti α ∧
        Tendsto α atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
        ∀ (j : ℕ) (G : BoundedContinuousFunction (ℕ → CompactGHP) ℝ)
          (a b : ℝ), a ≤ b → (∀ q, a ≤ G q ∧ G q ≤ b) →
          Filter.limsup (fun n =>
            |(∫ q, G q ∂((V n).map J).toMeasure) -
              ∫ q, G q ∂(ν.map J).toMeasure|) atTop ≤
            (b-a) * (K * twoThirds (2 * (α j : ℝ)) + η j) := by
    intro R hR radii hRad hRadR J
    have hJ : Measurable J := Measurable.of_eval fun i => measurable_properClosedBall (radii i)
    obtain ⟨a,ha,_,haAnti,ha0,hWin⟩ := original_intermediate_joint_windows_at_common_good_scales S₀ hGeo
      R hR radii hRad (fun α hα => U R α hR hα) (fun α hα _ =>
        actualIntermediateCompactLawAt_weak_of_original_finite_law F S₀ hWeak R α hR hα L hL hLim)
    obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp (ha0.eventually (Iio_mem_nhds (by norm_num : (0:ℝ≥0) < 1/2)))
    let α (j : ℕ) := a (j + j₀)
    have hα (j : ℕ) : 0 < α j := ha (j+j₀)
    have hαHalf (j : ℕ) : (2 : ℝ) * α j ≤ 1 := by
      have he : (α j : ℝ) < 1/2 := by exact_mod_cast hj₀ (j+j₀) (Nat.le_add_left _ _)
      linarith only [he]
    have hα0 : Tendsto α atTop (𝓝 0) := (tendsto_add_atTop_iff_nat j₀).mpr ha0
    let Y (j : ℕ) := intermediateBrownianSphere R (α j) hR (hα j)
    have hY (j : ℕ) : Measurable (fun w => toCompactGHP (Y j w)) :=
      measurable_intermediateBrownianSphere R (α j) hR (hα j)
    let T (j n : ℕ) := (U R (α j) hR (hα j) n).map (fun q i => compactClosedBallClass (radii i) q)
    let N (j : ℕ) := S₀.map (fun w i => compactBallGHP (Y j w).toProper (radii i))
    have hM (j : ℕ) : Tendsto (T j) atTop (𝓝 (N j)) := hWin (j+j₀)
    let δ (j : ℕ) := K * twoThirds (2 * (α j : ℝ))
    have hαReal : Tendsto (fun j => 2 * (α j : ℝ)) atTop (𝓝 0) := by
      simpa only [NNReal.coe_zero,mul_zero] using (NNReal.tendsto_coe.mpr hα0).const_mul (2 : ℝ)
    have hδ : Tendsto δ atTop (𝓝 0) := by
      have hCont := (Real.continuousAt_rpow_const 0 ((2:ℝ)/3) (Or.inr (by norm_num))).tendsto
      have hz : (0:ℝ)^((2:ℝ)/3) = 0 := Real.zero_rpow (by norm_num)
      rw [hz] at hCont
      simpa only [δ,twoThirds,Function.comp_apply,mul_zero] using (hCont.comp hαReal).const_mul K
    have hLaw (j : ℕ) :
        (N j).toMeasure = (S₀.toMeasure.map (fun w => toProperGHP (Y j w).toProper)).map J := by
      have hProper : Measurable (fun w => toProperGHP (Y j w).toProper) :=
        measurable_compactToProperClass.comp (hY j)
      rw [ProbabilityMeasure.toMeasure_map,Measure.map_map hJ hProper]
      congr 1
      funext w i
      exact (measuredBall_mk_proved (Y j w).toProper (radii i)).symm
    let η (j : ℕ) := totalVariationDistance (N j).toMeasure (ν.map J).toMeasure
    have hη : Tendsto η atTop (𝓝 0) := by
      apply tendsto_order.mpr
      refine ⟨fun b hb => Eventually.of_forall (fun j => hb.trans_le
        (totalVariationDistance_nonneg _ _)),?_⟩
      intro b hb
      let ε : ℝ≥0 := (b/2).toNNReal
      have hε : 0 < ε := Real.toNNReal_pos.mpr (by positivity)
      obtain ⟨τ,hτ,hSource⟩ := hTangent R hR ε hε
      filter_upwards [hα0.eventually (Iio_mem_nhds hτ)] with j hj
      obtain ⟨Q,hQ,hQ₁,hQ₂,hQgood⟩ := actual_tangent_ball_coupling_of_CLG_path_pair
        μS.toMeasure μP.toMeasure R _ _ ε (hSource (α j) (hα j) hj)
      let _ : IsProbabilityMeasure Q := hQ
      have ht := original_intermediate_tangent_joint_ball_tv_of_measured_coupling
        μS.toMeasure μP.toMeasure R (α j) hR (hα j) R ε radii hRadR hMarks Q hQ₁ hQ₂ hQgood
      change totalVariationDistance (N j).toMeasure (ν.map J).toMeasure < b
      rw [hLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
      have hεReal : (ε : ℝ) = b/2 := Real.coe_toNNReal _ (by positivity)
      exact ht.trans_lt (hεReal.trans_lt (half_lt_self hb))
    have hμ : ∀ j ε, 0 < ε → ∀ᶠ n in atTop,
        totalVariationDistance ((V n).map J).toMeasure (T j n).toMeasure ≤ δ j + ε := by
      intro j ε hε
      filter_upwards [hCouple C F A B hs W D S (α j) (hα j) (hαHalf j)
        ΩB νB BB hBB Z hZ hPath R hR L hL hLim ℕ radii hRadR ε hε,
        hFinite R (α j) hR (hα j)] with n hTV hU
      let p := ((U R (α j) hR (hα j) n).map compactToProperClass).toMeasure
      have hTP : p.map J = (T j n).toMeasure := by
        rw [ProbabilityMeasure.toMeasure_map]
        change (((U R (α j) hR (hα j) n).map compactToProperClass).toMeasure).map J = _
        rw [ProbabilityMeasure.toMeasure_map,Measure.map_map hJ measurable_compactToProperClass]
        rfl
      rw [ProbabilityMeasure.toMeasure_map,← hTP,event_tv_symm,show p = _ from hU]
      exact hTV
    refine ⟨probabilityMeasure_tendsto_of_intermediate_tv
      (fun n => (V n).map J) (ν.map J) T N δ η hδ hη hM hμ (fun _ => le_rfl),
      α,η,hα,haAnti.comp_strictMono (fun _ _ h => Nat.add_lt_add_right h j₀),hα0,hη,?_⟩
    intro j G a b hab hBounds
    exact probabilityMeasure_test_limsup_le_of_intermediate_tv
      (fun n => (V n).map J) (T j) (N j) (ν.map J) (δ j) (η j) (hM j) (hμ j)
      le_rfl G a b hab hBounds
  have hBalls (R : ℝ≥0) (hR : 0 < R) :
      Tendsto (fun n => (V n).map (fun q => measuredBall q R)) atTop
        (𝓝 (ν.map (fun q => measuredBall q R))) :=
    constant_joint_window_weak_at_zero R V ν
      (hWindows R hR (fun _ => R) (fun _ => hR) (fun _ => le_rfl)).1
  refine ⟨K,hK,hWindows,fun R hR G hG =>
    proper_test_limsup_le_two_exp_of_measured_ball_law V ν R (hBalls R hR) G hG,?_⟩
  exact proper_law_tendsto_of_measured_ball_laws V ν
    (fun r hr => hBalls r (Nat.cast_pos.mpr hr))

/-- The actual unbounded-space comparison first proves weak convergence
of the measured-ball laws at every positive radius. The same original
WP and Brownian laws then give the exact local-test limsup in §21.1. -/
theorem actual_projected_plane_window_laws_and_local_tests :
    ∃ spineScale : ℝ, 0 < spineScale ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = spineScale * BB ⟨t.val,t.property.1⟩ ω) →
        ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
        ∀ (μS : ProbabilityMeasure LifetimeLabelPaths) (μP : ProbabilityMeasure NonnegativeProperPlanePaths),
        let S₀ := μS.prod (⟨volume,inferInstance⟩ : ProbabilityMeasure I)
        let P₀ := S₀.toMeasure.prod contourMarkLaw
        (∀ᵐ w ∂S₀.toMeasure,
          RootGeodesic (originalMeasuredSphereLimitAt 1 zero_lt_one w.1 w.2).toPointedMeasured) →
        (∀ n, P₀.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
          empiricalUnitSphereAt w.1.1 0 w.2 n) =
            P₀.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
              empiricalUnitSphereAt w.1.1 w.1.2 w.2 n)) →
        (∀ (r : ℝ≥0) (hr : 0 < r) (ε : ℝ≥0), 0 < ε →
          ∃ τ : ℝ≥0, 0 < τ ∧ ∀ α : ℝ≥0, ∀ hα : 0 < α, α < τ →
            let tangentScale := ((r : ℝ) / α * cWP).toNNReal
            let hTangentScale : 0 < (tangentScale : ℝ) := Real.toNNReal_pos.mpr
              (mul_pos (div_pos (by exact_mod_cast hr) hα) actual_cWP_pos)
            CLGLocalizedPathPair μS.toMeasure μP.toMeasure r tangentScale hTangentScale ε) →
        Tendsto (fun k : ℕ => finiteMarkedNormalizedCompactLaw F (k+1) (by omega)) atTop
          (𝓝 (S₀.map (fun p => toCompactGHP (originalMeasuredSphereLimitAt cWP actual_cWP_pos p.1 p.2)))) →
        ∃ hProb : ∀ n, IsProbabilityMeasure
          (nativeScaledProjectedProperLaw A S (L n)⁻¹ (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal),
        let law (n : ℕ) : ProbabilityMeasure ProperGHP :=
          ⟨nativeScaledProjectedProperLaw A S (L n)⁻¹
            (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,hProb n⟩
        let planeLaw : ProbabilityMeasure ProperGHP := μP.map (fun w => toProperGHP (labelledPlane w.val))
        (∀ R : ℝ≥0, 0 < R → Tendsto
          (fun n => (law n).map (fun q => measuredBall q R)) atTop
          (𝓝 (planeLaw.map (fun q => measuredBall q R)))) ∧
        (∀ R : ℝ≥0, 0 < R → ∀ (test : BoundedContinuousFunction ProperGHP ℝ),
          (∀ x y, |test x - test y| ≤ localGHPDistance x y) →
          Filter.limsup (fun n =>
            |(∫ q, test q ∂(law n).toMeasure) - ∫ q, test q ∂planeLaw.toMeasure|) atTop ≤
            2 * Real.exp (-(R : ℝ))) := by
  obtain ⟨spineScale,hSpineScale,hCompare⟩ :=
    actual_projected_plane_window_tests_of_finite_law_and_tangent_coupling
      (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨spineScale,hSpineScale,?_⟩
  intro C F A B hs W D S ΩB _ νB _ BB hBB Z hZ hPath L hL hLim μS μP S₀ P₀
    hGeo hMarks hTangent hWeak
  obtain ⟨_,hProb,K,hK,hWindows,hLocal,_⟩ :=
    hCompare C F A B hs W D S ΩB νB BB hBB Z hZ hPath L hL hLim μS μP hGeo hMarks hTangent hWeak
  refine ⟨hProb,?_,?_⟩
  · intro R hR
    exact constant_joint_window_weak_at_zero R _ _
      (hWindows R hR (fun _ => R) (fun _ => hR) (fun _ => le_rfl)).1
  · intro R hR test hLip
    apply hLocal R hR test
    let _ : MetricSpace ProperGHP := properClassMetric
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,NNReal.coe_one,one_mul]
    exact hLip x y

/-- Conditional proof of the infinite projected limit (21.3), including
the actual intermediate radius, exact distance and area units, and the
two limits in their prescribed order. The finite laws supplied here are
the literal same physical laws as (Y.13); the two classical Brownian
laws are the original contour and plane codes. -/
theorem actual_projected_plane_weak_of_finite_law_and_tangent_coupling :
    ∃ spineScale : ℝ, 0 < spineScale ∧
      ∀ (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (A : SupportedRealizations) (B : SourceBundle M hc)
        (hs : ∀ k : ℕ, WP.Stable 0 ((k+1)+2))
        (W : ∀ k : ℕ, ClassicalWPTypeSource B 0 ((k+1)+2) (hs k))
        (D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k) (W k) F)
        (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = spineScale * BB ⟨t.val,t.property.1⟩ ω) →
        ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
        ∀ (μS : ProbabilityMeasure LifetimeLabelPaths) (μP : ProbabilityMeasure NonnegativeProperPlanePaths),
        let S₀ := μS.prod (⟨volume,inferInstance⟩ : ProbabilityMeasure I)
        let P₀ := S₀.toMeasure.prod contourMarkLaw
        (∀ᵐ w ∂S₀.toMeasure,
          RootGeodesic (originalMeasuredSphereLimitAt 1 zero_lt_one w.1 w.2).toPointedMeasured) →
        (∀ n, P₀.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
          empiricalUnitSphereAt w.1.1 0 w.2 n) =
            P₀.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
              empiricalUnitSphereAt w.1.1 w.1.2 w.2 n)) →
        (∀ (r : ℝ≥0) (hr : 0 < r) (ε : ℝ≥0), 0 < ε →
          ∃ τ : ℝ≥0, 0 < τ ∧ ∀ α : ℝ≥0, ∀ hα : 0 < α, α < τ →
            let tangentScale := ((r : ℝ) / α * cWP).toNNReal
            let hTangentScale : 0 < (tangentScale : ℝ) := Real.toNNReal_pos.mpr
              (mul_pos (div_pos (by exact_mod_cast hr) hα) actual_cWP_pos)
            CLGLocalizedPathPair μS.toMeasure μP.toMeasure r tangentScale hTangentScale ε) →
        Tendsto (fun k : ℕ => finiteMarkedNormalizedCompactLaw F (k+1) (by omega)) atTop
          (𝓝 (S₀.map (fun p => toCompactGHP (originalMeasuredSphereLimitAt cWP actual_cWP_pos p.1 p.2)))) →
        ∃ hProb : ∀ n, IsProbabilityMeasure
          (nativeScaledProjectedProperLaw A S (L n)⁻¹ (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal),
        let law (n : ℕ) : ProbabilityMeasure ProperGHP :=
          ⟨nativeScaledProjectedProperLaw A S (L n)⁻¹
            (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal,hProb n⟩
        let planeLaw : ProbabilityMeasure ProperGHP := μP.map (fun w => toProperGHP (labelledPlane w.val))
        Tendsto law atTop (𝓝 planeLaw) := by
  obtain ⟨spineScale,hSpineScale,hCore⟩ :=
    actual_projected_plane_window_tests_of_finite_law_and_tangent_coupling
      (G := G) (H := H) (M := M) (hc := hc)
  refine ⟨spineScale,hSpineScale,?_⟩
  intro C F A B hs W D S ΩB _ νB _ BB hBB Z hZ hPath L hL hLim μS μP S₀ P₀
    hGeo hMarks hTangent hWeak
  obtain ⟨_,hProb,_,_,_,_,hLimit⟩ :=
    hCore C F A B hs W D S ΩB νB BB hBB Z hZ hPath L hL hLim μS μP hGeo hMarks hTangent hWeak
  exact ⟨hProb,hLimit⟩

end WP.V5.Brownian.BC.WPQStarClassCoupling
