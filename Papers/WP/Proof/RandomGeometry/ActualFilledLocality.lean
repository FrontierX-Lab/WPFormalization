import Papers.WP.Proof.Spectral.ActualJointEnergyTail
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.Canonical
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPDictionary
import Papers.WP.Proof.Probability.StandardWiener
import Papers.WP.Proof.Probability.V5SpineClassicalProposal.BrownianPath
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledAreaDictionary

/-! Locality of cusp filling and the area-rooted limit. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open WP.V5.Stage1.NativeQuotient

open scoped _root_.Topology NNReal ENNReal MatrixGroups UpperHalfPlane BoundedContinuousFunction
open MeasureTheory
open Set
open Filter
open ProbabilityTheory
open Common
open FiniteWPAreaLaw
open WP.V5.Brownian.BC.Geometry
open WP.V5.Local
open WP.V5.Local.Representation
open WP.V5.Local.Joint
open WP.V5.Local.Statements
open WP.V5.Local.WPSource
open WP.V5.Stage1
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.ActualFilledNormal
open WP.V5.MeasuredGeometry
open WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.External
open WP.External.HyperbolicPacking
open VertexRoot
open InfiniteAreaClassLaw
open WP.Probability.SpineClassicalProposal
open WP.V5.MeasuredGeometry.CompactGlobal
open WP.Probability.Wiener
open WP.V5.Brownian.BC.FiniteForestGeometry
open WP.V5.Brownian.BC.QInfiniteRealization

set_option maxHeartbeats 3600000 in
-- The old WP root and the native probability law have dependent metric witnesses.
/-- Convergence in total variation of every fixed measured ball. -/
theorem joint_filled_root_balls :
    let R : SupportedRealizations := Classical.choice supportedRealizations_nonempty
    let S := canonicalSpineSource halfType
    let hs : ∀ k : ℕ, WP.Stable 0 (k+3) := fun _ => by unfold WP.Stable; omega
    ∃ h : SmoothCompactMetricTarget,
          ∃ hLift : NativeSeedLiftExists R,
          ∀ r : ℝ≥0, Tendsto (fun k : ℕ => WP.V5.Local.Factorial.totalVariationDistance
            ((oldFilledRootLaw (W₀) (hs k) (wpFilledProperGHPObservationWithMetricDictionary
              (W₀) (hs k) h)).map
              (fun x => measuredBall x r))
            ((nativeFilledClassLawWithLiftWitness R hLift S).map (fun x => measuredBall x r)))
              atTop (𝓝 0) := by
  let R : SupportedRealizations := Classical.choice supportedRealizations_nonempty
  let S := canonicalSpineSource halfType
  let hs (k : ℕ) : WP.Stable 0 (k+3) := by unfold WP.Stable; omega
  obtain ⟨h, σ, _, hLimit⟩ :=
    actual_wp_qstar_filled_old_root_ball_tv_with_metric_dictionary
      (A := A₀) (hc := (AC₀).complete_domain)
  let ν := standardWienerPathLaw.toMeasure
  let B (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) := w t
  let _ : IsProbabilityMeasure ν := inferInstance
  have hB : IsBrownianReal B ν := coordinate_isBrownian_standardWienerPathLaw
  obtain ⟨Z, hZ, hPath⟩ := exists_ae_brownianPath ν B hB σ
  refine ⟨h,?_⟩
  exact hLimit quotientClassicalGeometry actualFiniteWPNormalizedGeometrySource R B₀ hs W₀
    (fun k => actualFiniteWPDictionary (N := k+1) ((W₀).typeData 0 (k+3) (hs k)))
    S (C(ℝ≥0, ℝ)) ν B hB Z hZ hPath

set_option maxHeartbeats 3600000 in
-- The old WP root and the native probability law have dependent metric witnesses.
/-- The old area-rooted laws converge weakly to the native filled law. -/
theorem joint_filled_root_weak :
    let R : SupportedRealizations := Classical.choice supportedRealizations_nonempty
    let S := canonicalSpineSource halfType
    let hs : ∀ k : ℕ, WP.Stable 0 (k+3) := fun _ => by unfold WP.Stable; omega
    ∃ h : SmoothCompactMetricTarget,
          let read := fun k => wpFilledProperGHPObservationWithMetricDictionary (W₀) (hs k) h
          ∃ hRead : ∀ k, MeasurableFilledState (W₀) (hs k) (read k),
          ∃ hOldRead : ∀ k, AEMeasurable (oldFilledRootKernel (W₀) (hs k) (read k))
            (wpProbability (G₀) 0 (k+3)),
          ∃ hLift : NativeSeedLiftExists R,
          ∃ ν : ProbabilityMeasure ProperGHP, (ν : Measure ProperGHP) =
            nativeFilledClassLawWithLiftWitness R hLift S ∧
            Tendsto (wpOldRootProbability (W₀) hs read hRead hOldRead) atTop (𝓝 ν) := by
  let R : SupportedRealizations := Classical.choice supportedRealizations_nonempty
  let S := canonicalSpineSource halfType
  let hs (k : ℕ) : WP.Stable 0 (k+3) := by unfold WP.Stable; omega
  obtain ⟨h, σ, _, hLimit⟩ :=
    actual_wp_qstar_filled_old_root_probability_weak_with_metric_dictionary
      (A := A₀) (hc := (AC₀).complete_domain)
  let ν := standardWienerPathLaw.toMeasure
  let B (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) := w t
  let _ : IsProbabilityMeasure ν := inferInstance
  have hB : IsBrownianReal B ν := coordinate_isBrownian_standardWienerPathLaw
  obtain ⟨Z, hZ, hPath⟩ := exists_ae_brownianPath ν B hB σ
  refine ⟨h,?_⟩
  exact hLimit quotientClassicalGeometry actualFiniteWPNormalizedGeometrySource R B₀ hs W₀
    (fun k => actualFiniteWPDictionary (N := k+1) ((W₀).typeData 0 (k+3) (hs k)))
    S (C(ℝ≥0, ℝ)) ν B hB Z hZ hPath

end WP.V5.Brownian.BC.WPQStarClassCoupling
