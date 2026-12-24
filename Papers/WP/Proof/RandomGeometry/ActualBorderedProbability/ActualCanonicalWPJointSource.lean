import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPRestriction
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPMarkedLengthLaw
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCommonApplication
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseActual
import Papers.WP.Proof.Geometry.ActualFullCollarOnWP
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges

/-! The labelled cut, volume and spectral source on the common measured WP family. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking MeasureTheory Set
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization

/-- The physical comparison on the same classes and the actual moduli measures
used by the all-genus realization, including all boundary faces. -/
theorem actual_joint_cohomological_comparison
    (g n : ℕ) (L : Fin n → ℝ) (st : Stable g n) (hp : ∀ i, 0 ≤ L i) :
    let D := (I₀).classes g n
    (actualWPModuliMeasure g n L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
        (dimension g n).factorial :=
  ((G₀).volume_polynomial g n L st hp).trans
    (physical_shifted_class_integral_eq_boundary_polynomial ((I₀).classes g n) st L).symm

local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀

set_option maxHeartbeats 1900000 in
-- The marked and unmarked descriptions share a dependent moduli family.
theorem actual_joint_wp_cut_source :
    (G₀).Moduli = actualWPModuli ∧ (G₀).wpMeasure = actualWPModuliMeasure ∧
    External.ShortFillingGeometry.AmbientCurveCompatibility A₀ T₀ ∧
    SourceGraphCertificates W₀ ∧ CollarGeometry G₀ H₀ T₀ ∧ MirzakhaniIntegration G₀ H₀ T₀ ∧
    Nonempty (MulticurveRestrictionGeometry G₀ H₀ T₀) ∧
    ∃ J : ClassicalBorderedSlices W₀, ∀ g n (st : Stable g n) L hL,
      (J.typeSource g n st).family.measure L hL = actualWPStableMeasure g n st L hL ∧
      (J.typeSource g n st).toOriginal L hL = (actualWPStableModuliEquiv g n L st hL).symm := by
  have AC := actual_canonical_WP_ambient_curve_compatibility I₀ h₀
  exact ⟨rfl, rfl, AC, fun g n st X =>
    ActualOperator.closedDifferentialGraph_singleValued (sourceLift W₀ g n st X).group,
    Stage1.CollarLifted.actual_collar_geometry A₀ T₀ AC,
    actual_canonical_WP_mirzakhaniIntegration I₀ h₀, ⟨actualCanonicalWPRestriction I₀ h₀⟩,
    exists_actual_canonical_positive_WP_bordered_slices I₀ h₀⟩

end WP.V5.GenuineChildCut
