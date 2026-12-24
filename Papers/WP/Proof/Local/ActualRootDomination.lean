import Papers.WP.Proof.Geometry.ActualModifiedArea.PointedRootAreaBias
import Papers.WP.Proof.Geometry.ActualModifiedArea.RootMean
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! Domination by the regularized area root on the actual WP spheres. -/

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

namespace WP.V5.Spectral.ModifiedArea

open private FinitePositiveFilledRootMean wpNewRootBarycenterWithMetricDictionary
  from Papers.WP.Proof.Geometry.ActualModifiedArea.PointedRootAreaBias
open WP.V5.Stage1.NativeQuotient
open scoped ENNReal
open Set
open MeasureTheory
open WP.External
open WP.External.HyperbolicPacking
open WP.V5.Local
open WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Local.Statements
open WP.V5.Local.Joint
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.DenseEndpoint
open WP.V5.MeasuredGeometry
open WP.V5.MeasuredGeometry.CompactGlobal
open WP.V5.Geometry.ConformalNormal.MetricConstruction
open Filter
open WP.V5.Spectral.CuspRelative
open WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledWeightArea
open WP.V5.Geometry.ConformalNormal

set_option maxHeartbeats 2700000 in
-- Reduce the metric, sphere and source indices of the two root kernels together.
/-- The new probability law is exactly the area-biased barycenter. -/
theorem joint_filled_root_barycenter (n : ℕ) (hn : 3 ≤ n) (hs : WP.Stable 0 n) :
    ∃ h : SmoothCompactMetricTarget,
    ∃ hRead : MeasurableFilledState (W₀) hs (wpFilledProperGHPObservationWithMetricDictionary
      (W₀) hs h),
    ∃ hMean : FinitePositiveFilledRootMean (W₀) hs h,
      wpNewRootBarycenterWithMetricDictionary (W₀) hn hs h hRead hMean =
        newFilledRootLaw (W₀) hs (wpFilledProperGHPObservationWithMetricDictionary (W₀) hs h) :=
  wp_new_filled_root_barycenter_with_metric_dictionary W₀ T₀ μ₀
    (markedBoundarySource J₀).slices hn hs quotientClassicalGeometry

set_option maxHeartbeats 2700000 in
-- Reduce the metric, sphere and source indices of the two root kernels together.
/-- The constant depends on depth and precedes every finite sphere and bounded test. -/
theorem joint_filled_root_domination :
    ∃ h : SmoothCompactMetricTarget,
    ∃ E : ℝ, 0 < E ∧ ∀ τ : ℝ, 0 ≤ τ → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (hn : 3 ≤ n) (hs : WP.Stable 0 n) (f : ProperGHP → ℝ≥0∞),
      Measurable f → (∀ c, f c ≤ 1) →
      ∃ hRead : MeasurableFilledState (W₀) hs (wpFilledProperGHPObservationWithMetricDictionary
        (W₀) hs h),
      ∃ hMean : FinitePositiveFilledRootMean (W₀) hs h,
        (∫⁻ c, f c ∂oldFilledRootLaw (W₀) hs (wpFilledProperGHPObservationWithMetricDictionary
          (W₀) hs h)) ≤
          ENNReal.ofReal C * (∫⁻ c, f c ∂wpNewRootBarycenterWithMetricDictionary (W₀) hn hs h
            hRead hMean) +
            ENNReal.ofReal (E * Real.exp (-τ)) :=
  wp_area_biased_root_domination_with_metric_dictionary W₀ T₀ μ₀
    (markedBoundarySource J₀).slices quotientClassicalGeometry

set_option maxHeartbeats 2700000 in
-- Reduce the metric, sphere and source indices of the two root kernels together.
/-- The corresponding bound for the unnormalized root integrals. -/
theorem joint_filled_area_test :
    ∃ E : ℝ, 0 < E ∧ ∀ τ : ℝ, 0 ≤ τ → ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 3 ≤ n →
    ∀ hs : WP.Stable 0 n,
    ∀ F : ∀ X : (G₀).Moduli 0 n (fun _ => 0), FilledWPSphere (W₀) hs X → ℝ≥0∞,
    (∀ X p, F X p ≤ 1) →
      (ENNReal.ofReal (2*Real.pi*((n:ℝ)-2)))⁻¹ *
        (∫⁻ X, oldRootTest (W₀) hs F X ∂wpProbability (G₀) 0 n) ≤
      ENNReal.ofReal B *
        ((∫⁻ X, wpModifiedArea (W₀) hs X ∂wpProbability (G₀) 0 n)⁻¹ *
          ∫⁻ X, newRootTest (W₀) hs F X ∂wpProbability (G₀) 0 n) +
        ENNReal.ofReal (E * Real.exp (-τ)) :=
  wp_filled_root_test_domination W₀ T₀ μ₀
    (markedBoundarySource J₀).slices

end WP.V5.Spectral.ModifiedArea
