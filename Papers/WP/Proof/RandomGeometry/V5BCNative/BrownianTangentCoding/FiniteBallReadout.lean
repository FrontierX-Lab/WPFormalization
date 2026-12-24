import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalSphereBorel
import Papers.WP.Proof.Local.QuotientClassBorel.Restriction
import Papers.WP.Proof.Geometry.ProperClosedBallBorel

/-! The fixed-radius readout of the original finite Brownian code in (Y.14),
at its distinguished root with its exact rescaled natural area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace WP.V5.Brownian.TangentCoding
open Set Metric MeasureTheory WP.V5.MeasuredGeometry
open WP.V5.MeasuredGeometry.CompactProper WP.V5.MeasuredGeometry.CompactGlobal
open WP.V5.Brownian.MeasuredReroot
open WP.V5.Local.QuotientClassBorel WP.V5.Local.Statements
open scoped unitInterval NNReal ENNReal

private theorem scaledUnitSphere_toProperClass (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ))
    (w : LifetimeLabelPaths) :
    toProperGHP (scaledUnitSphere Λ hΛ w) =
      compactToProperClass (compactGHPRescale Λ hΛ (Λ ^ 4) (measuredUnitSphereAt w 0)) := by
  let X := finiteCodePointedMeasured 1 zero_le_one w.1 w.2 w.2.continuous
  have hX : measuredUnitSphereAt w 0 = toCompactGHP X := measuredUnitSphereAt_zero w
  rw [hX]
  have hRescale : compactGHPRescale Λ hΛ (Λ ^ 4) (toCompactGHP X) =
      toCompactGHP (scaleCompact X Λ hΛ (Λ ^ 4)) := by rfl
  rw [hRescale, compactToProperClass_mk]
  rfl

private theorem measurable_unitSphereAt_zero :
    Measurable (fun w : LifetimeLabelPaths => measuredUnitSphereAt w 0) := by
  exact Measurable.of_uncurry_right (f := measuredUnitSphereAt) measurable_measuredUnitSphereAt

private theorem measurable_brownian_rescaled_proper_readout (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)) :
    Measurable (fun w : LifetimeLabelPaths =>
      compactToProperClass (compactGHPRescale Λ hΛ (Λ ^ 4) (measuredUnitSphereAt w 0))) := by
  let _ : MetricSpace CompactGHP := compactClassMetric
  have hScale : Measurable (compactGHPRescale Λ hΛ (Λ ^ 4)) :=
    (compact_ghp_rescale_lipschitz Λ hΛ (Λ ^ 4)).continuous.measurable
  exact measurable_compactToProperClass.comp (hScale.comp measurable_unitSphereAt_zero)

/-- Fixed-radius measured closed balls of the actual rescaled duration-one
Brownian sphere are Borel functions of its two original paths. -/
theorem measurable_scaledUnitSphere_closedBall (Λ r : ℝ≥0) (hΛ : 0 < (Λ : ℝ)) :
    Measurable (fun w : LifetimeLabelPaths => compactBallGHP (scaledUnitSphere Λ hΛ w) r) := by
  let q (w : LifetimeLabelPaths) :=
    compactToProperClass (compactGHPRescale Λ hΛ (Λ ^ 4) (measuredUnitSphereAt w 0))
  have hq : Measurable q := measurable_brownian_rescaled_proper_readout Λ hΛ
  have hRead : Measurable (fun x : ProperGHP => measuredBall x r) := measurable_properClosedBall r
  have h : Measurable (fun w : LifetimeLabelPaths => measuredBall (q w) r) := hRead.comp hq
  have he : (fun w : LifetimeLabelPaths => measuredBall (q w) r) =
      (fun w : LifetimeLabelPaths => compactBallGHP (scaledUnitSphere Λ hΛ w) r) := by
    funext w
    have hw : toProperGHP (scaledUnitSphere Λ hΛ w) = q w :=
      scaledUnitSphere_toProperClass Λ hΛ w
    exact (congrArg (fun x => measuredBall x r) hw.symm).trans
      (measuredBall_mk_proved (scaledUnitSphere Λ hΛ w) r)
  exact he ▸ h

/-- The stochastic window reduction for (Y.14) uses the actual Borel
finite-sphere marginal. Only the infinite plane readout remains a
measurability input to this version. -/
theorem natural_brownian_tangent_coupling_of_plane_readout
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μS : Measure LifetimeLabelPaths) (μP : Measure ProperPlanePaths)
    (finite : Ω → LifetimeLabelPaths) (plane : Ω → ProperPlanePaths)
    (hFinite : Measurable finite) (hPlane : Measurable plane)
    (hMargS : P.map finite = μS) (hMargP : P.map plane = μP)
    (r Λ : ℝ≥0) (hΛ : 0<(Λ:ℝ))
    (hReadP : Measurable (fun w => compactBallGHP (labelledPlane w) r))
    (F : Set Ω) (ε : ℝ≥0∞) (hF : 1-ε ≤ P F) :
    let T := (Λ:ℝ)^4
    let hT : 0<T := pow_pos hΛ 4
    let e (ω : Ω) := dilatedPath T ((Λ:ℝ)^2) (finite ω).1
    let z (ω : Ω) := dilatedPath T Λ (finite ω).2
    let p (ω : Ω) := realFiniteCodeProjection T hT.le (e ω) (z ω)
    let q (ω : Ω) := planeCodeProjection (plane ω).val.1 (plane ω).val.2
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
      Q.map Prod.snd = μP.map (fun w => compactBallGHP (labelledPlane w) r) ∧
      1-ε ≤ Q {w | w.1=w.2} :=
  natural_brownian_tangent_coupling_of_raw_marginals P μS μP finite plane hFinite hPlane
    hMargS hMargP r Λ hΛ (measurable_scaledUnitSphere_closedBall Λ r hΛ) hReadP F ε hF

end WP.V5.Brownian.TangentCoding
