import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteBallReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneWindowReadout

/-! The original measured-ball reduction (Y.14) on the actual Borel
closed-ball readouts of both original code marginals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace WP.V5.Brownian.TangentCoding

open Set Metric MeasureTheory WP.V5.MeasuredGeometry
open scoped ENNReal NNReal

/-- With the original raw path coupling and its measured-window probability
estimated as in Curien–Le Gall, both natural measured-ball marginals are
actual Borel pushforwards. The plane lifetime is nonnegative, as in the
two-sided BES(3) code. -/
theorem natural_brownian_tangent_coupling_of_nonnegative_raw_marginals
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μS : Measure LifetimeLabelPaths) (μP : Measure NonnegativeProperPlanePaths)
    (finite : Ω → LifetimeLabelPaths) (plane : Ω → NonnegativeProperPlanePaths)
    (hFinite : Measurable finite) (hPlane : Measurable plane)
    (hMargS : P.map finite = μS) (hMargP : P.map plane = μP)
    (r Λ : ℝ≥0) (hΛ : 0<(Λ:ℝ))
    (F : Set Ω) (ε : ℝ≥0∞) (hF : 1-ε ≤ P F) :
    let T := (Λ:ℝ)^4
    let hT : 0<T := pow_pos hΛ 4
    let e (ω : Ω) := dilatedPath T ((Λ:ℝ)^2) (finite ω).1
    let z (ω : Ω) := dilatedPath T Λ (finite ω).2
    let p (ω : Ω) := realFiniteCodeProjection T hT.le (e ω) (z ω)
    let q (ω : Ω) := planeCodeProjection (plane ω).val.val.1 (plane ω).val.val.2
    (∀ ω ∈ F, ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ T ∧
      (∀ t ∈ Icc 0 T, p ω t ∈ closedBall (p ω 0) (r:ℝ) → t ∈ Icc 0 a ∪ Icc b T) ∧
      (∀ t, q ω t ∈ closedBall (q ω 0) (r:ℝ) → t ∈ Icc 0 a ∪ Icc (b-T) 0) ∧
      (∀ t ∈ Icc 0 a ∪ Icc b T, p ω t ∈ closedBall (p ω 0) (r:ℝ) ↔
        q ω (tangentTime T a t) ∈ closedBall (q ω 0) (r:ℝ)) ∧
      (∀ v ∈ Icc 0 a ∪ Icc b T, ∀ w ∈ Icc 0 a ∪ Icc b T,
        p ω v ∈ closedBall (p ω 0) (r:ℝ) → p ω w ∈ closedBall (p ω 0) (r:ℝ) →
          dist (p ω v) (p ω w) = dist (q ω (tangentTime T a v)) (q ω (tangentTime T a w)))) →
    ∃ Q : Measure (CompactGHP × CompactGHP), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = μS.map (fun w => compactBallGHP (scaledUnitSphere Λ hΛ w) r) ∧
      Q.map Prod.snd = μP.map (fun w => compactBallGHP (labelledPlane w.val) r) ∧
      1-ε ≤ Q {w | w.1=w.2} := by
  intro T hT e z p q hWindow
  have hReadS := measurable_scaledUnitSphere_closedBall Λ r hΛ
  have hReadP := measurable_nonnegative_labelledPlane_closedBall r
  let hZ (ω : Ω) : Continuous (z ω) :=
    continuous_dilatedPath T Λ (finite ω).2 (finite ω).2.continuous
  let A (ω : Ω) := (finiteCodePointedMeasured T hT.le (e ω) (z ω) (hZ ω)).toProper
  have hSame (ω : Ω) :
      compactBallGHP (scaledUnitSphere Λ hΛ (finite ω)) r = compactBallGHP (A ω) r := by
    obtain ⟨g,hg,hμ⟩ := dilated_finite_code_rooted_measured_isometry Λ hΛ
      (finite ω).1 (finite ω).2 (finite ω).1.continuous (finite ω).2.continuous
    obtain ⟨gR,hgR,hμR,_⟩ := BC.SmoothNativeBalls.restrict_same_isometry
      (scaledUnitSphere Λ hΛ (finite ω)).toPointedMeasured (A ω).toPointedMeasured g hg hμ r
    exact Quot.sound ⟨gR,hgR,hμR⟩
  have hA : Measurable (fun ω => compactBallGHP (A ω) r) := by
    rw [show (fun ω => compactBallGHP (A ω) r) =
      (fun ω => compactBallGHP (scaledUnitSphere Λ hΛ (finite ω)) r) from
        funext (fun ω => (hSame ω).symm)]
    exact hReadS.comp hFinite
  obtain ⟨_,Q,hQ,hQ₁,hQ₂,hQF⟩ := natural_brownian_tangent_coupling_from_window_event
    P Λ r e z (fun ω => (plane ω).val.val.1) (fun ω => (plane ω).val.val.2)
    hZ (fun ω => (plane ω).val.val.2.continuous) (fun ω => (plane ω).val.property)
    F ε hF hWindow hA (hReadP.comp hPlane)
  refine ⟨Q,hQ,?_,?_,hQF⟩
  · rw [hQ₁,← hMargS,Measure.map_map hReadS hFinite]
    exact Measure.map_congr (Filter.Eventually.of_forall fun ω => (hSame ω).symm)
  · rw [hQ₂,← hMargP,Measure.map_map hReadP hPlane]
    rfl

end WP.V5.Brownian.TangentCoding
