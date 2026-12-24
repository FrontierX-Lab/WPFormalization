import Papers.WP.Proof.Spectral.Huang.Sublinear.FirstMomentAtSupport
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! The sublinear first moment for the canonical WP law at the specified support. -/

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
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.CriticalCountProof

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
-- The ambient and bordered geometry share the same labelled source and WP measure.
/-- Lemma S.7 for the actual WP family and every positive support length. -/
theorem actual_sublinear_sharp_first_moment
    (b : HuangBump) (L : ℝ) (hL : 0 < L)
    (hsupp : tsupport (huangBumpConvolution b) ⊆ Icc (-L) L) :
    ∃ C I bf : ℝ, ∃ n₀ : ℕ, 1 ≤ C ∧ 0 ≤ I ∧ 0 ≤ bf ∧ 2 ≤ n₀ ∧
      (∀ q : Polynomial ℝ, |identityTerm b q| ≤ I * realPolynomialNorm q) ∧
      (∀ Q : ℕ, 1 ≤ Q → |parabolicTerm b 1 L Q| ≤ bf * (Q : ℝ)) ∧
      ∀ (g n : ℕ), n₀ ≤ n → C * (n + 1 : ℝ) ≤ (g : ℝ) →
        ∃ hg : 3 ≤ g,
          |huangOrbitalExpectation G₀ H₀ g n (huangConvolutionTest b 1) L -
            huangLeadingOrbital (huangConvolutionTest b 1)| ≤
              C * (n + 1 : ℝ) ^ 2 / (g : ℝ) ∧
          C * (n + 1 : ℝ) ^ 2 / (g : ℝ) ≤ (g : ℝ) ∧
          ∀ Q : ℕ, 1 ≤ Q →
            (∫ X, actualTrace M₀ B₀ W₀ g n (by unfold Stable; omega) X b Q 1 L
              ∂wpProbability G₀ g n) ≤
                SharpFirstMoment.firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q) ∧
            ∀ p : Polynomial ℝ, (Polynomial.X * p).natDegree ≤ Q →
              Integrable (fun X => actualTrace M₀ B₀ W₀ g n (by unfold Stable; omega) X b Q p L)
                (wpProbability G₀ g n) :=
  NormalSourceMean.sublinear_sharp_first_moment_at_support G₀ H₀ M₀ B₀ W₀
    (markedBoundarySource J₀) b L hL hsupp

end WP.V5.GenuineChildCut
