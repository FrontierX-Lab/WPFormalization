import Papers.WP.Proof.Spectral.Huang.JointCompletion.Source
import Papers.WP.Proof.Spectral.Joint.ActualJointRealization
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryFamily
import Papers.WP.Proof.Spectral.Huang.Polynomial.NormalizedBump

/-! The positive-density and cusp limits on one canonical WP family. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology CompactlySupported

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral WP.V5.AmbientSpectral WP.V5.Spectral.AmbientPositive
open WP.V5.Spectral.PositiveDensityLimit WP.V5.Spectral.PhysicalFamily
open WP.V5.Spectral.JointCompletion

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "M₀" => markedBoundaryFamily J₀
local notation "D₀" => markedBoundarySource J₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

/-- The same pair of measures realizes the finite and infinite density results and the
uniform closed low-energy bound, including sequences with bounded genus. -/
theorem actual_joint_cusp_spectrum_and_low_tail :
    SpectralJointTarget A₀ B₀ W₀ M₀ D₀ T₀ μ₀ AC₀ actualJointSpectralGeometry
      actualJointSpectralRealization γ₀ normalizedHuangBump :=
  actual_positive_cusp_spectra_and_uniform_low_tail A₀ B₀ W₀ M₀ D₀ T₀ μ₀ AC₀
    actualJointSpectralGeometry actualJointSpectralRealization γ₀ normalizedHuangBump

end WP.V5.GenuineChildCut
