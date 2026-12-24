import Papers.WP.Proof.External.BorderedGeodesicClassics
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCuts
import Papers.WP.Proof.Spectral.Joint.ActualJointRealization
import Papers.WP.Proof.Spectral.Huang.Polynomial.NormalizedBump
import Papers.WP.Proof.Spectral.FixedEnergy.RareGapCollisionProbability
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralMovingOriginalGap

/-! Corollary 16.3 for the physical spectral gap of the actual WP family. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups _root_.Topology

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers WP.Probability
open WP.V5.Task2.CriticalMoving.Next WP.V5.Spectral WP.V5.Spectral.CriticalCountProof
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.FixedEnergy WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.SharpCountMatching
open WP.V5.Spectral.HeckeScalarProof WP.V5.AmbientSpectral WP.V5.Spectral.FunnelEnergyProof

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "MI₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀
local notation "M₀" => markedBoundaryCarrier AC₀ J₀ MI₀
local notation "S₀" => actualJointSpectralGeometry

set_option maxHeartbeats 3000000 in
-- The original count and gap use the same actual source and cut atlas.
/-- The probability, expected multiplicity and conditional single-mode law of (16.7). -/
theorem actual_corollary_16_3_rare
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hRare : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (t : ℝ) (ht : 0 < t) (htq : t < 1 / 4) :
    let μ g := wpProbability G₀ g (n g)
    let Y g (X : (G₀).Moduli g (n g) (fun _ => 0)) := 1 / 4 - sourceActualGap W₀ γ₀ g (n g) X
    let N g := sourcePositiveCountNat W₀ γ₀ actual_joint_spectral_regularity g (n g)
      (1 / 4 - t) (sub_lt_self _ ht)
    let s g := (n g : ℝ) ^ 2 / g
    Tendsto (fun g => (∫ X, (N g X : ℝ) ∂μ g) / s g) atTop
      (𝓝 (edgeIntensityConstant * edgeProfileTailLength t)) ∧
    Tendsto (fun g => (μ g).real {X | t ≤ Y g X} / s g) atTop
      (𝓝 (edgeIntensityConstant * edgeProfileTailLength t)) ∧
    Tendsto (fun g => (μ g).real {X | t ≤ Y g X ∧ N g X = 1} /
      (μ g).real {X | t ≤ Y g X}) atTop (𝓝 1) := by
  exact wp_actual_rare_gap_from_original_source M₀ B₀ W₀ (markedBoundarySource J₀)
    T₀ AC₀ (actualCanonicalWPCuts I₀ h₀) MI₀ γ₀ actual_joint_spectral_regularity S₀
    (AmbientSpectralRealization.toLegacy (A := M₀) actualJointSpectralRealization)
    FunnelLongWaist.literalFunnelFamily (by norm_num [WP.Stable])
    SchulzeExact.literalNormalSourceFamily NativeFullAssembly.literal_core_geodesic_background
    WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics normalizedHuangBump
    n hn hRare WP.Geometry.Classical.bordered_geodesic_classics t ht htq

set_option maxHeartbeats 3000000 in
-- Compare the actual first positive energy and the source gap in the canonical family.
/-- The physical gap on a cusped surface is the first rank capped at one quarter. -/
theorem actual_gap_first_energy {g n : ℕ} (hs : WP.Stable g n) (hn : 0 < n)
    (X : (G₀).Moduli g n (fun _ => 0)) :
    sourceActualGap W₀ γ₀ g n X = originalCriticalEnergy S₀ X 0 := by
  exact source_positive_cusp_gap_eq_original_first_energy M₀ B₀ W₀ γ₀
    actual_joint_spectral_regularity S₀
    (AmbientSpectralRealization.toLegacy (A := M₀) actualJointSpectralRealization) hs hn X

set_option maxHeartbeats 3000000 in
-- The spectral realization is read in the same dependent family at every genus.
/-- The three moment ranges of (16.8)–(16.10), variance and relative convergence. -/
theorem actual_corollary_16_3_moments
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop) :
    let E (g : ℕ) (X : (G₀).Moduli g (n g) (fun _ => 0)) :=
      1 / 4 - sourceActualGap W₀ γ₀ g (n g) X
    let M (g : ℕ) := ∫ X, E g X ∂wpProbability G₀ g (n g)
    let c (g : ℕ) := cuspScale g (n g)
    let K₂ := edgeIntensityConstant * (∫ y in Ici (0 : ℝ), (edgeProfile y) ^ 2)
    (∀ p : ℝ, 0 < p → p < 1 → Tendsto (fun g =>
      (∫ X, (E g X) ^ p ∂wpProbability G₀ g (n g)) / (c g) ^ (2 * p)) atTop
        (𝓝 (edgeIntensityConstant ^ p * Real.Gamma (1 - p)))) ∧
    (∃ E₀ : ℝ, 0 < E₀ ∧ ∀ᶠ g : ℕ in atTop,
      |M g - (c g) ^ 2 / (4 * Real.pi ^ 2) * Real.log (1 / c g)| ≤ E₀ * (c g) ^ 2) ∧
    (∀ p : ℝ, 1 < p → Tendsto (fun g =>
      (∫ X, (E g X) ^ p ∂wpProbability G₀ g (n g)) / (c g) ^ 2) atTop
      (𝓝 (edgeIntensityConstant * (∫ y in Ici (0 : ℝ), (edgeProfile y) ^ p)))) ∧
    (0 < K₂ ∧ Tendsto (fun g =>
      variance (E g) (wpProbability G₀ g (n g)) / (K₂ * (c g) ^ 2)) atTop (𝓝 1) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun g =>
        (wpProbability G₀ g (n g)).real {X | ε ≤ |E g X / M g|}) atTop (𝓝 0)) := by
  exact wp_moving_gap_moments_16_8_10 M₀ B₀ W₀ (markedBoundarySource J₀)
    T₀ AC₀ (actualCanonicalWPCuts I₀ h₀) (actualCanonicalWPRestriction I₀ h₀) MI₀
    FunnelLongWaist.literalFunnelFamily (by norm_num [WP.Stable])
    γ₀ actual_joint_spectral_regularity S₀
    (AmbientSpectralRealization.toLegacy (A := M₀) actualJointSpectralRealization)
    normalizedHuangBump SchulzeExact.literalNormalSourceFamily
    NativeFullAssembly.literal_core_geodesic_background
    WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics n hc hclog

end WP.V5.GenuineChildCut
