import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Complete
import Papers.WP.Proof.Spectral.Huang.AllGenusCuspCompletion.Orbital
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.PositiveApplication

/-! The critical planar functional and the normalized WP orbital statistic. -/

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
open WP.V5.Spectral WP.V5.AmbientSpectral WP.V5.Spectral.AmbientPositive
open WP.V5.Spectral.PositiveDensityLimit WP.V5.Spectral.PositiveDensityRadon
open WP.V5.Spectral.PositiveTransferError WP.V5.Spectral.PositiveBudgets
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.DetectorProof WP.V5.Spectral.PositiveDensityTransfer
open WP.V5.Spectral.PhysicalEnergy WP.V5.Spectral.PhysicalFamily
open scoped CompactlySupported

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1

local notation "S₀" => actualJointSpectralGeometry
local notation "R₀" => actualJointSpectralRealization
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "M₀" => markedBoundaryFamily J₀
local notation "D₀" => markedBoundarySource J₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

open WP.V5.Stage1.PositiveFunctional
open WP.V5.Stage1.OrbitalEndpoint WP.V5.CuspComplete

local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀

set_option maxHeartbeats 3000000 in
-- The orbital statistic and the marked slices refer to the same actual moduli spaces.
/-- Equations 19.7 and 19.8 for the same critical planar functional.
The common cutoff is chosen from the test before taking either limit. -/
theorem actual_cusp_orbital_limits (f : ℝ → ℝ)
    (hs : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (he : Function.Even f) :
    ∃ T B : ℝ, 0 < T ∧ 0 < B ∧ HuangTest f T B ∧
      Tendsto (fun lam : ℝ => lam⁻¹ * orbitalFunctional M₀ lam f T) atTop
        (𝓝 (criticalOrbitalFunctional M₀ f T)) ∧
      ∀ gs ns : ℕ → ℕ, Tendsto ns atTop atTop →
        Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 0) →
        (∀ᶠ i in atTop, Integrable (fun X : (G₀).Moduli (gs i) (ns i) (fun _ => 0) =>
          huangPrimitiveOrbital H₀ X f T / (ns i : ℝ)) (wpProbability G₀ (gs i) (ns i))) ∧
        Tendsto (fun i => ∫ X : (G₀).Moduli (gs i) (ns i) (fun _ => 0),
          |huangPrimitiveOrbital H₀ X f T / (ns i : ℝ) - criticalOrbitalFunctional M₀ f T|
            ∂wpProbability G₀ (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨T,B,hT,hB,hf,_,_,_,_,hlim⟩ :=
    cusp_dominated_functional_smooth_source M₀ W₀ (D₀).slices (D₀).native f hs hc he
  refine ⟨T,B,hT,hB,hf,hlim,?_⟩
  intro gs ns hn hr
  exact original_full_orbital_cusp_dominated_l1 H₀ T₀ μ₀ A₀ AC₀ B₀ W₀
    (D₀).slices M₀ (D₀).native gs ns hn hr f T B hf

end WP.V5.GenuineChildCut
