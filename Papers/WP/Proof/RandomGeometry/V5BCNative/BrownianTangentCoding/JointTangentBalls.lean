import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneLocalLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.BorelSourceMarginals
import Papers.WP.Proof.Local.QuotientClassBorel.Restriction

/-! Transport the one Curien–Le Gall path coupling to the two entire proper
classes. Its success event matches all smaller measured balls jointly. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Set Metric MeasureTheory WP.V5.MeasuredGeometry
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding
open WP.V5.Local.Statements WP.V5.Local.QuotientClassBorel

/-- The two genuine proper measured classes, sampled together on the
original path coupling, agree at every fixed finite list of smaller
radii on the SAME conditional success event. The finite code has its
original Λ-distance and Λ⁴-area scaling. -/
theorem natural_brownian_tangent_proper_joint_balls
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
    ∃ Q : Measure (ProperGHP × ProperGHP), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = μS.map (fun w => toProperGHP (scaledUnitSphere Λ hΛ w)) ∧
      Q.map Prod.snd = μP.map (fun w => toProperGHP (labelledPlane w.val)) ∧
      ∀ (d : ℕ) (radii : Fin d → ℝ≥0), (∀ i, radii i ≤ r) →
        1-ε ≤ Q {xy | ∀ i, measuredBall xy.1 (radii i) = measuredBall xy.2 (radii i)} := by
  intro T hT e z p q hWindow
  let hZ (ω : Ω) : Continuous (z ω) :=
    continuous_dilatedPath T Λ (finite ω).2 (finite ω).2.continuous
  let X (ω : Ω) := scaledUnitSphere Λ hΛ (finite ω)
  let Y (ω : Ω) := labelledPlane (plane ω).val
  let A (ω : Ω) := (finiteCodePointedMeasured T hT.le (e ω) (z ω) (hZ ω)).toProper
  have hSame (ω : Ω) (s : ℝ≥0) : compactBallGHP (X ω) s = compactBallGHP (A ω) s := by
    obtain ⟨g,hg,hμ⟩ := dilated_finite_code_rooted_measured_isometry Λ hΛ
      (finite ω).1 (finite ω).2 (finite ω).1.continuous (finite ω).2.continuous
    obtain ⟨gR,hgR,hμR,_⟩ := BC.SmoothNativeBalls.restrict_same_isometry
      (X ω).toPointedMeasured (A ω).toPointedMeasured g hg hμ s
    exact Quot.sound ⟨gR,hgR,hμR⟩
  have hA : Measurable (fun ω => compactBallGHP (A ω) r) := by
    rw [show (fun ω => compactBallGHP (A ω) r) =
      (fun ω => compactBallGHP (X ω) r) from funext (fun ω => (hSame ω r).symm)]
    exact (measurable_scaledUnitSphere_closedBall Λ r hΛ).comp hFinite
  have hY : Measurable (fun ω => compactBallGHP (Y ω) r) :=
    (measurable_nonnegative_labelledPlane_closedBall r).comp hPlane
  have hGood := (natural_brownian_tangent_coupling_from_window_event
    P Λ r e z (fun ω => (plane ω).val.val.1) (fun ω => (plane ω).val.val.2)
    hZ (fun ω => (plane ω).val.val.2.continuous) (fun ω => (plane ω).val.property)
    F ε hF hWindow hA hY).1
  let H (ω : Ω) := (toProperGHP (X ω),toProperGHP (Y ω))
  have hSX := measurable_scaledUnitSphere_proper Λ hΛ
  have hPY := measurable_nonnegative_labelledPlane_proper
  have hH : Measurable H := (hSX.comp hFinite).prodMk (hPY.comp hPlane)
  let Q := P.map H
  refine ⟨Q,(Measure.isProbabilityMeasure_map_iff hH.aemeasurable).mpr inferInstance,?_,?_,?_⟩
  · rw [← hMargS,Measure.map_map measurable_fst hH,Measure.map_map hSX hFinite]
    rfl
  · rw [← hMargP,Measure.map_map measurable_snd hH,Measure.map_map hPY hPlane]
    rfl
  · intro d radii hR
    let D : Set (ProperGHP × ProperGHP) :=
      {xy | ∀ i, measuredBall xy.1 (radii i) = measuredBall xy.2 (radii i)}
    change 1-ε ≤ P.map H D
    refine hF.trans ((measure_mono ?_).trans (Measure.le_map_apply hH.aemeasurable D))
    intro ω hω i
    have hIso := hGood ω hω (radii i) (hR i)
    change measuredBall (toProperGHP (X ω)) (radii i) =
      measuredBall (toProperGHP (Y ω)) (radii i)
    rw [measuredBall_mk_proved,measuredBall_mk_proved,hSame]
    exact Quot.sound hIso

end WP.V5.Brownian.TangentCoding
