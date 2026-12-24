import Papers.WP.Proof.Spectral.Huang.Critical.CriticalAtSupportMoment
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! Critical monomial and first-moment estimates for the actual WP family. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open Set MeasureTheory Filter Real Polynomial
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.NormalSourceMean WP.V5.Spectral.CriticalCountProof
open WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.DetectorProof WP.V5.Spectral.SharpFirstMoment

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "MI₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀
local notation "M₀" => markedBoundaryCarrier AC₀ J₀ MI₀

set_option maxHeartbeats 3000000 in
-- Identify the canonical coefficients on the common marked WP atlas.
/-- Equation J.37 on this family for the supplied support, without a lower cusp cutoff. -/
theorem actual_critical_monomial_at_support
    (b : HuangBump) (L : ℝ) (hL : 0 < L)
    (hsupp : tsupport (huangBumpConvolution b) ⊆ Set.Icc (-L) L) (M : ℝ) (hM : 0 < M) :
    ∃ C : ℕ, ∃ E : OriginalOrbitalExpansion G₀ H₀ (huangCanonicalCoefficients G₀ H₀ M₀) C,
    ∃ Z : ℝ, 0 ≤ Z ∧ ∃ ht : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) Z,
    ∃ θ : ℝ, 0 < θ ∧ ∃ K : ℕ, 2 ≤ K ∧
      ∀ᶠ g : ℕ in atTop, ∀ n : ℕ, (n + 1 : ℝ) ≤ M * sqrt g →
        let ω := polynomialCoefficientLinear G₀ H₀ M₀ (huangCanonicalCoefficients G₀ H₀ M₀)
          C n E b L Z ht
        ∀ q j : ℕ, 2 ≤ q → 1 ≤ j → j < q → (L + 2) * q ≤ (g : ℝ) ^ θ →
          |huangOrbitalExpectation G₀ H₀ g n (huangPolynomialTest b (Polynomial.X ^ j))
            ((j : ℝ) * L) / (g : ℝ) -
            ∑ i ∈ Finset.Icc 1 (q - 1), ω i (Polynomial.X ^ j) / (g : ℝ) ^ i| ≤
              ((K * q : ℕ) : ℝ) ^ (K * q) / (g : ℝ) ^ q * (n + 1 : ℝ) ^ q := by
  exact critical_monomial_at_support G₀ H₀ M₀ B₀ W₀ (markedBoundarySource J₀) b L hL hsupp M hM

set_option maxHeartbeats 3000000 in
-- Probability and signed polynomial integrability use the same normalized WP measure.
/-- The trace bound holds uniformly in Q, including the unpunctured surfaces. -/
theorem actual_critical_first_moment_at_support
    (b : HuangBump) (L : ℝ) (hL : 0 < L)
    (hsupp : tsupport (huangBumpConvolution b) ⊆ Icc (-L) L) :
    ∃ I bf : ℝ, 0 ≤ I ∧ 0 ≤ bf ∧
      (∀ p : Polynomial ℝ, |identityTerm b p| ≤ I * realPolynomialNorm p) ∧
      (∀ Q : ℕ, 1 ≤ Q → |parabolicTerm b 1 L Q| ≤ bf * (Q : ℝ)) ∧
      ∀ M : ℝ, 0 < M → ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ g : ℕ in atTop, ∃ hg : 3 ≤ g,
        ∀ n : ℕ, (n + 1 : ℝ) ≤ M * sqrt g →
        IsProbabilityMeasure (wpProbability G₀ g n) ∧
        |huangOrbitalExpectation G₀ H₀ g n (huangConvolutionTest b 1) L -
          huangLeadingOrbital (huangConvolutionTest b 1)| ≤
            ((K * 2 : ℕ) : ℝ) ^ (K * 2) * ((n + 1 : ℝ) ^ 2 / g) ∧
        ((K * 2 : ℕ) : ℝ) ^ (K * 2) * ((n + 1 : ℝ) ^ 2 / g) ≤ (g : ℝ) ∧
        ∀ Q : ℕ, 1 ≤ Q →
          (Integrable (fun X => actualTrace M₀ B₀ W₀ g n (by unfold Stable; omega) X b Q 1 L)
            (wpProbability G₀ g n) ∧
          (∫ X, actualTrace M₀ B₀ W₀ g n (by unfold Stable; omega) X b Q 1 L
            ∂wpProbability G₀ g n) ≤ firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q)) ∧
          ∀ p : Polynomial ℝ, (Polynomial.X * p).natDegree ≤ Q →
            Integrable (fun X => actualTrace M₀ B₀ W₀ g n (by unfold Stable; omega) X b Q p L)
              (wpProbability G₀ g n) ∧
            Integrable (fun X => huangPrimitiveOrbital H₀ X
              (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * L)) (wpProbability G₀ g n) := by
  exact critical_first_moment_at_support G₀ H₀ M₀ B₀ W₀ (markedBoundarySource J₀) b L hL hsupp

end WP.V5.GenuineChildCut
