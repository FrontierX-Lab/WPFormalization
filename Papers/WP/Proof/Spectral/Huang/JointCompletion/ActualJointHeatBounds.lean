import Papers.WP.Proof.Geometry.SimpleSmallWaist.OriginalAllDensityTail
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SmallTimeOrbitalTail
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryFamily
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! The simple-curve intensities and the two small-time heat bounds on one WP family. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open Set MeasureTheory Filter
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.ShortCount WP.V5.Spectral.AllGenusShort
open WP.V5.Spectral.SimpleOneEdge WP.V5.Stage1.SmallWaist
open WP.V5.Stage1.RegularizedHeat WP.V5.Stage1.RegularizedHeat.HeatExpectation
open scoped ENNReal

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
local notation "M₀" => markedBoundaryFamily J₀
local notation "D₀" => markedBoundarySource J₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

set_option maxHeartbeats 3000000 in
-- Resolve the common WP moduli and measure projections in the dependent integrals.
/-- The count and inverse-length bounds hold for every small radius with the same
constant and cusp threshold, including genus zero. -/
theorem actual_joint_short_simple_intensity (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ g n : ℕ, N ≤ n → (g : ℝ) ≤ α * (n : ℝ) →
        originalSingleCutDensity T₀ g n 0 ≤ C * (n : ℝ) ∧
        (∀ x : ℝ, 0 ≤ x →
          originalSingleCutDensity T₀ g n 0 ≤ originalSingleCutDensity T₀ g n x ∧
          originalSingleCutDensity T₀ g n x ≤ Real.exp x * originalSingleCutDensity T₀ g n 0) ∧
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          Integrable (fun X => simpleCurveCount H₀ X s) (wpProbability G₀ g n) ∧
          Integrable (fun X => simpleInverseSum (H := H₀) X s) (wpProbability G₀ g n) ∧
          (∫ X, simpleCurveCount H₀ X s ∂wpProbability G₀ g n) =
            (∫ x in Icc 0 s, x * originalSingleCutDensity T₀ g n x) ∧
          (∫ X, simpleCurveCount H₀ X s ∂wpProbability G₀ g n) ≤ C * (n : ℝ) * s ^ 2 ∧
          (∫ X, simpleInverseSum (H := H₀) X s ∂wpProbability G₀ g n) ≤ C * (n : ℝ) * s := by
  exact original_all_density_short_simple_intensity T₀ μ₀ A₀ AC₀ B₀ W₀
    (D₀).slices M₀ (D₀).native α hα

set_option maxHeartbeats 3000000 in
-- Resolve the common WP moduli and measure projections in the dependent integrals.
/-- On the same moduli spaces the omitted waist interval is open at its right end. -/
theorem actual_joint_short_waist_removal (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (he : Function.Even f) (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ g n : ℕ, N ≤ n → (g : ℝ) ≤ α * (n : ℝ) →
        ∀ d ∈ Icc (0 : ℝ) 1,
          Integrable (fun X => smallStatistic H₀ f d X) (wpProbability G₀ g n) ∧
          (∫ X, smallStatistic H₀ f d X ∂wpProbability G₀ g n) / (n : ℝ) ≤
            C * d ^ 2 * (1 + |Real.log d|) := by
  exact original_all_density_short_waist_removal T₀ μ₀ A₀ AC₀ B₀ W₀
    (D₀).slices M₀ (D₀).native f hf hc he α hα

set_option maxHeartbeats 3000000 in
-- Resolve the common WP moduli and measure projections in the dependent integrals.
/-- The uncut heat orbital sum on the positive time axis is real and nonnegative. -/
theorem actual_joint_heat_real {g n : ℕ} (X : (G₀).Moduli g n (fun _ => 0))
    (t : ℝ) (ht : 0 < t) :
    (actualWpFullHeatOrbital W₀ X (t : ℂ)).im = 0 ∧
      0 ≤ (actualWpFullHeatOrbital W₀ X (t : ℂ)).re := by
  exact actual_wp_full_heat_orbital_real_nonnegative W₀ X t ht

set_option maxHeartbeats 3000000 in
-- Resolve the common WP moduli and measure projections in the dependent integrals.
/-- Both estimates of (V.14) use the original density parameter and a common constant. -/
theorem actual_joint_small_time_orbital (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ g n : ℕ, N ≤ n → (g : ℝ) ≤ α * (n : ℝ) →
        (∀ t : ℝ, 0 < t → t ≤ 1 →
          Integrable (fun X : (G₀).Moduli g n (fun _ => 0) =>
            (actualWpFullHeatOrbital W₀ X (t : ℂ)).re / (n : ℝ)) (wpProbability G₀ g n) ∧
          (∫ X : (G₀).Moduli g n (fun _ => 0), (actualWpFullHeatOrbital W₀ X (t : ℂ)).re / (n : ℝ)
            ∂wpProbability G₀ g n) ≤ C * Real.sqrt t) ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          (∀ᵐ X : (G₀).Moduli g n (fun _ => 0) ∂wpProbability G₀ g n,
            IntegrableOn (fun t : ℝ => (actualWpFullHeatOrbital W₀ X (t : ℂ)).re / ((n : ℝ) * t))
              (Ioc (0 : ℝ) ε)) ∧
          Integrable (fun X : (G₀).Moduli g n (fun _ => 0) =>
            ∫ t in Ioc (0 : ℝ) ε, (actualWpFullHeatOrbital W₀ X (t : ℂ)).re / ((n : ℝ) * t))
            (wpProbability G₀ g n) ∧
          (∫ X : (G₀).Moduli g n (fun _ => 0),
            (∫ t in Ioc (0 : ℝ) ε, (actualWpFullHeatOrbital W₀ X (t : ℂ)).re / ((n : ℝ) * t))
            ∂wpProbability G₀ g n) ≤ C * Real.sqrt ε) := by
  obtain ⟨C, hC, N, hN, h⟩ :=
    actual_wp_orbital_heat_small_time_with_time_integrability T₀ A₀ AC₀ B₀ W₀ μ₀
      (D₀).slices M₀ (D₀).native (1 / α) (by positivity)
  refine ⟨C, hC, N, hN, fun g n hn hg => h g n hn ?_⟩
  rw [one_div, inv_mul_le_iff₀ hα]
  exact hg

end WP.V5.GenuineChildCut
