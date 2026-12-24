import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.TraceSupportLength
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! The positive-density trace moment for the canonical WP law and labelled surfaces. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral WP.V5.Spectral.PositiveBudgets

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀

set_option maxHeartbeats 2400000 in
-- The labelled surfaces, orbit integral and trace use the same canonical WP family.
/-- The fixed convolution is supported in the prescribed positive radius. -/
theorem actual_joint_wp_positive_trace_first_moment
    (b : HuangBump) (L : ℝ) (hL : 0 < L)
    (hsupp : tsupport (huangBumpConvolution b) ⊆ Icc (-L) L)
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi (0 : ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ g : ℕ, N ≤ g → ∀ n : ℕ,
      (n : ℝ) / (g : ℝ) ∈ K → ∀ Q : ℕ, 1 ≤ Q → ∀ hs : Stable g n,
      Integrable (fun X : (G₀).Moduli g n (fun _ => 0) =>
        WP.V5.AmbientSpectral.actualTrace A₀ B₀ W₀ g n hs X b Q 1 L) (wpProbability G₀ g n) ∧
      (∫ X : (G₀).Moduli g n (fun _ => 0),
        WP.V5.AmbientSpectral.actualTrace A₀ B₀ W₀ g n hs X b Q 1 L ∂wpProbability G₀ g n) ≤
        C * (g : ℝ) * (1 + (Q : ℝ)) := by
  obtain ⟨_, _, _, _, _, MI, _, J, _⟩ := actual_joint_wp_cut_source
  exact compact_positive_trace_first_moment_of_support T₀ MI A₀ AC₀ B₀ W₀
    (markedBoundaryFamily J) (markedBoundarySource J) b L hL hsupp K hK hpos

end WP.V5.GenuineChildCut
