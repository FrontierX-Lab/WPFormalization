import Papers.WP.Proof.Spectral.Huang.AmbientPositiveLowTail.Source
import Papers.WP.Proof.Spectral.Joint.ActualJointRealization
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryFamily
import Papers.WP.Proof.Spectral.Huang.Polynomial.NormalizedBump

/-! The canonical WP positive-density limit and its uniform low-energy tail. -/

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
open WP.V5.Spectral.AmbientPositiveLowTail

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

set_option maxHeartbeats 3000000 in
-- Matching the canonical WP operator graphs with the bordered slices unfolds both realizations.
/-- The canonical WP family has the physical compact-uniform L¹ limit and its orbital
characterization, no atom at zero and the rescaled square-root bound on closed prefixes. -/
theorem actual_joint_positive_density_family_with_low_tail :
    ∃! ν : PositiveDensity → WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
      ((Continuous ν ∧ AmbientActualFamilyProperty A₀ B₀ W₀ γ₀ ν ∧
        ∀ (F : C_c(ActualOperator.LowEnergy, ℝ)) (K : Set PositiveDensity), IsCompact K →
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 3 ≤ N ∧ ∀ g : ℕ, N ≤ g → ∀ n : ℕ, ∀ hs : Stable g n,
            ∀ lam ∈ K, (n : ℝ) / (g : ℝ) = lam.val →
              (∫ X : (G₀).Moduli g n (fun _ => 0),
                |(∫ e, F e ∂ActualOperator.lowEnergyMeasure (sourceLift W₀ g n hs X).group
                  (γ₀ g n hs X)) / (g : ℝ) - (∫ e, F e ∂(ν lam).toMeasure)|
                ∂wpProbability G₀ g n) < ε) ∧ AmbientCharacterization M₀ ν) ∧
      (∀ lam : PositiveDensity, (ν lam).toMeasure {e | e.val = 0} = 0) ∧
      ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 / 4 ∧
        ∀ α : ℝ, 0 < α → ∃ C : ℝ, 0 < C ∧
          ∀ lam : PositiveDensity, 1 / α ≤ lam.val →
            ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
              ((ENNReal.ofReal lam.val)⁻¹ • (ν lam).toMeasure) {e | e.val ≤ t} ≤
                ENNReal.ofReal (C * Real.sqrt t) :=
  actual_positive_density_family_with_low_tail A₀ B₀ W₀ actualJointSpectralGeometry
    actualJointSpectralRealization γ₀ M₀ D₀ T₀ μ₀ AC₀ normalizedHuangBump

end WP.V5.GenuineChildCut
