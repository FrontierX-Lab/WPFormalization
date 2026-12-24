import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.EndpointWaist
import Papers.WP.Proof.Spectral.Huang.ActualDenseFullL1.OriginalEndpoint
import Papers.WP.Proof.Spectral.Huang.AllGenusCuspCompletion.Orbital
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.ExactEndpointPairs
import Papers.WP.Proof.Spectral.Huang.UniformCuspOrbital.Actual
import Papers.WP.Proof.Geometry.SimpleSmallWaist.OriginalAllDensityTail
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! The simple and full orbital limits at unbounded cusp density. -/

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

namespace WP.V5.CuspComplete

open scoped _root_.Topology ENNReal BigOperators
open Set
open Filter
open MeasureTheory
open WP.External
open WP.RandomGeometry
open WP.Task2.CoefficientsWindows
open WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry
open WP.V5.Local.Joint
open WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Spectral
open WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.Stage1.SimpleFirstMean
open WP.V5.Stage1.SmallWaist
open WP.V5.Stage1.SimpleTruncatedMoments
open WP.V5.Stage1.OrbitalEndpoint
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.Stage1.RegularizedHeat.CuspDenseComplex
open WP.V5.CoefficientsVolume.SimpleWaist
open WP.V5.OrbitalPartition
open WP.V5.ActualOrbitalSplit
open WP.V5.DenseSimple
open WP.V5.DenseNonsimpleL1
open WP.V5.AHPairWindows
open WP.V5.NSSecond
open WP.V5.NonsimpleL2
open WP.V5.DenseNonsimpleMean
open WP.V5.Stage1.SimplePairs
open WP
open WP.V5.Stage1.PositiveFunctional
open WP.V5.Spectral.AllGenusShort
open WP.V5.Spectral.SimpleOneEdge
open WP.V5.Spectral.CuspUniform
open WP.V5.DenseFullL1

set_option maxHeartbeats 3800000 in
-- The statistics reduce through the canonical geometry and its marked slices.
/-- The simple waist statistic in the cusp-dominated regime. -/
theorem joint_simple_waist_l1 (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop)
    (W : ℝ → ℝ) (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hSupp : HasCompactSupport W) (hEven : Function.Even W) :
    (∀ᶠ j in atTop, Integrable (fun X : (G₀).Moduli (gs j) (ns j) (fun _ => 0) =>
      fullStatistic (H₀) W X / (ns j : ℝ)) (wpProbability (G₀) (gs j) (ns j))) ∧
    Tendsto (fun j => ∫ X : (G₀).Moduli (gs j) (ns j) (fun _ => 0),
      |fullStatistic (H₀) W X / (ns j : ℝ)-criticalSimpleFunctional jointTheory (G₀) W|
      ∂wpProbability (G₀) (gs j) (ns j)) atTop (𝓝 0) :=
  original_full_simple_endpoint_waist_l1 H₀ T₀ μ₀ A₀ AC₀ B₀ W₀
    (markedBoundarySource J₀).slices (markedBoundaryFamily J₀)
    (markedBoundarySource J₀).native
    gs ns hg hd W hW hSupp hEven

set_option maxHeartbeats 3800000 in
-- The statistics reduce through the canonical geometry and its marked slices.
/-- The orbital limit on every diverging genus sequence. -/
theorem joint_diverging_orbital_l1 (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (hr : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝 0))
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) (hsm : ContDiff ℝ (⊤ : ℕ∞) f) :
    (∀ᶠ j in atTop, Integrable (fun X : (G₀).Moduli (gs j) (ns j) (fun _ => 0) =>
      huangPrimitiveOrbital (H₀) X f T / (ns j : ℝ)) (wpProbability (G₀) (gs j) (ns j))) ∧
    Tendsto (fun j => ∫ X : (G₀).Moduli (gs j) (ns j) (fun _ => 0),
      |huangPrimitiveOrbital (H₀) X f T / (ns j : ℝ)-criticalOrbitalFunctional
        (markedBoundaryFamily J₀) f T|
      ∂wpProbability (G₀) (gs j) (ns j)) atTop (𝓝 0) :=
  original_cusp_diverging_genus_orbital_law T₀ A₀ AC₀ B₀ W₀
    (markedBoundarySource J₀).slices (markedBoundaryFamily J₀)
    (markedBoundarySource J₀).native μ₀ gs ns hg hn hr f T B hf hsm

set_option maxHeartbeats 3800000 in
-- The statistics reduce through the canonical geometry and its marked slices.
/-- The same absolute first-moment limit with no lower growth condition on genus. -/
theorem joint_all_genus_orbital_l1 (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (hr : Tendsto (fun m => (gs m : ℝ) / (ns m : ℝ)) atTop (𝓝 0))
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    (∀ᶠ m in atTop, Integrable (fun X : (G₀).Moduli (gs m) (ns m) (fun _ => 0) =>
      huangPrimitiveOrbital (H₀) X f T / (ns m : ℝ)) (wpProbability (G₀) (gs m) (ns m))) ∧
    Tendsto (fun m => ∫X : (G₀).Moduli (gs m) (ns m) (fun _ => 0),
      |huangPrimitiveOrbital (H₀) X f T / (ns m : ℝ) - criticalOrbitalFunctional
        (markedBoundaryFamily J₀) f T|
        ∂wpProbability (G₀) (gs m) (ns m)) atTop (𝓝 0) :=
  original_full_orbital_cusp_dominated_l1 H₀ T₀ μ₀ A₀ AC₀ B₀ W₀
    (markedBoundarySource J₀).slices (markedBoundaryFamily J₀)
    (markedBoundarySource J₀).native gs ns hn hr f T B hf

set_option maxHeartbeats 3800000 in
-- The statistics reduce through the canonical geometry and its marked slices.
/-- The squared simple error for a bounded test on a compact length interval. -/
theorem joint_simple_second_moment (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    Tendsto (fun j => ∫ X : (G₀).Moduli (gs j) (ns j) (fun _ => 0),
      (simpleSum (H₀) X L f / (ns j : ℝ) -
        ∫ t in Icc 0 L, f t*t*criticalPlanarDensity jointTheory (G₀) t)^2
      ∂wpProbability (G₀) (gs j) (ns j)) atTop (𝓝 0) :=
  original_dense_simple_wp_mean_square_zero H₀ T₀ μ₀ A₀ AC₀ B₀
    gs ns hg hd L hL f hf C hbound

set_option maxHeartbeats 3800000 in
-- The statistics reduce through the canonical geometry and its marked slices.
/-- First moments uniformly over all densities above a positive threshold. -/
theorem joint_uniform_first_moment (f : ℝ → ℝ) (T B0 : ℝ)
    (hf : HuangTest f T B0) (hsm : ContDiff ℝ (⊤ : ℕ∞) f) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ g : ℕ, N ≤ g → ∀ n : ℕ, a * (g : ℝ) ≤ (n : ℝ) →
        Integrable (fun X : (G₀).Moduli g n (fun _ => 0) =>
          huangPrimitiveOrbital (H₀) X f T / (n : ℝ)) (wpProbability (G₀) g n) ∧
        (∫ X : (G₀).Moduli g n (fun _ => 0),
          |huangPrimitiveOrbital (H₀) X f T / (n : ℝ)| ∂wpProbability (G₀) g n) ≤ C :=
  actual_full_orbital_uniform_first_moment T₀ μ₀ A₀ AC₀ B₀ W₀
    (markedBoundarySource J₀).slices (markedBoundaryFamily J₀)
    (markedBoundarySource J₀).native f T B0 hf hsm a ha

set_option maxHeartbeats 3800000 in
-- The statistics reduce through the canonical geometry and its marked slices.
/-- The short-waist bound including the logarithmic term at the origin. -/
theorem joint_waist_removal (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hSupp : HasCompactSupport f) (hEven : Function.Even f)
    (alpha : ℝ) (hAlpha : 0 < alpha) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, 3 ≤ N0 ∧
      ∀ g n : ℕ, N0 ≤ n → (g : ℝ) ≤ alpha * (n : ℝ) →
        ∀ d ∈ Icc (0 : ℝ) 1,
          Integrable (fun X => smallStatistic (H₀) f d X) (wpProbability (G₀) g n) ∧
          (∫ X, smallStatistic (H₀) f d X ∂wpProbability (G₀) g n) / (n : ℝ) ≤
            C * d^2 * (1 + |Real.log d|) :=
  original_all_density_short_waist_removal T₀ μ₀ A₀ AC₀ B₀ W₀
    (markedBoundarySource J₀).slices (markedBoundaryFamily J₀)
    (markedBoundarySource J₀).native f hf hSupp hEven alpha hAlpha

end WP.V5.CuspComplete
