import Papers.WP.Proof.Spectral.Huang.OddPositive
import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtension.Complete
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualRadon.SupportedRadon

/-! Recover the original Radon measure from odd cusp counts by the leading
quadratic coefficient, with no density or regularity imposed on it. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.OriginalDetector

open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource
open NormalSourceMean CriticalCountProof CriticalMeanProof SmoothCertificate
open PositiveDensityLimit WeightedExtension ActualDistribution WP.V5.Task2.CriticalMoving
open Set MeasureTheory Real Filter Polynomial
open scoped _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : HuangCarrierGeometry G H} {b : HuangBump}
  (E : SourceWeightedExtension G H A b) (n : ℕ) (hn : 1 ≤ n)

include hn in
private theorem evaluate_limit (φ : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Tendsto (fun i => coefficientLinear G H A b n
      (shiftedChebyshevTruncation (huangMultiplierA b) φ i)) atTop (𝓝 (E.functional n φ)) := by
  have ha := zero_lt_one.trans (bump_multiplier_gt_one b)
  simp only [coefficientLinear_apply, ← E.polynomial n hn]
  exact E.polynomial_functional_tendsto n hn _ φ hf _ (error_tendsto _ ha φ hf E.order)
    (error_jets _ ha.le φ hf E.order)

include hn in
private theorem evaluate_smul (c : ℝ) (φ : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) φ) :
    E.functional n (fun x => c * φ x) = c * E.functional n φ := by
  have hh := evaluate_limit E n hn _ (contDiff_const.mul hf :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => c * φ x))
  simp_rw [truncation_const_mul, map_smul, smul_eq_mul] at hh
  exact tendsto_nhds_unique hh ((evaluate_limit E n hn φ hf).const_mul c)

include hn in
private theorem evaluate_add (φ ψ : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    E.functional n (fun x => φ x + ψ x) = E.functional n φ + E.functional n ψ := by
  have hh := evaluate_limit E n hn (fun x => φ x - -ψ x) (hf.sub hg.neg)
  simp_rw [truncation_sub _ _ _ hf.continuous hg.neg.continuous, map_sub] at hh
  have he := tendsto_nhds_unique hh ((evaluate_limit E n hn φ hf).sub
    (evaluate_limit E n hn _ hg.neg))
  have hneg : E.functional n (fun x => -ψ x) = -E.functional n ψ := by
    simpa only [neg_one_mul] using evaluate_smul E n hn (-1) ψ hg
  simpa only [sub_neg_eq_add, hneg] using he

private def testEval (hn : 1 ≤ n) : MultiplierTest →ₗ[ℝ] ℝ where
  toFun φ := E.functional n (testQuotient φ)
  map_add' φ ψ := by
    have he : testQuotient (φ+ψ : MultiplierTest) =
        fun x => testQuotient φ x + testQuotient ψ x := by
      funext x
      exact add_div _ _ _
    rw [he]
    exact evaluate_add E n hn _ _
      (testQuotient_exceptional φ (multiplier_test_exceptional φ)).1
      (testQuotient_exceptional ψ (multiplier_test_exceptional ψ)).1
  map_smul' c φ := by
    have he : testQuotient (c • φ : MultiplierTest) = fun x => c * testQuotient φ x := by
      funext x
      exact mul_div_assoc _ _ _
    rw [he]
    exact evaluate_smul E n hn c _
      (testQuotient_exceptional φ (multiplier_test_exceptional φ)).1

include hn in
private theorem testEval_zero (φ : MultiplierTest)
    (h : ∀ x ∈ Icc 0 (huangMultiplierA b), testQuotient φ =ᶠ[𝓝 x] (fun _ => 0)) :
    testEval E n hn φ = 0 := by
  have hz := E.polynomial n hn (0 : Polynomial ℝ)
  rw [← coefficientLinear_apply G H A b n, map_zero] at hz
  simp only [Polynomial.eval_zero] at hz
  have hj : JetBound (2 * E.exponent + 2) (huangMultiplierA b) (testQuotient φ) 0 := by
    refine ⟨le_rfl, ?_⟩
    intro j _ x hx
    rw [(h x hx).iteratedDeriv_eq j]
    simp
  have hh := E.continuity n hn (testQuotient φ) (fun _ => 0) 0
    (testQuotient_exceptional φ (multiplier_test_exceptional φ)).1 contDiff_const
    (by simpa only [sub_zero] using hj)
  simpa only [testEval, LinearMap.coe_mk, AddHom.coe_mk, hz, sub_zero, mul_zero, abs_nonpos_iff]
    using hh

include hn in
private theorem evaluate_quadratic (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) :
    E.functional n ξ = E.W0 ξ + n * E.W1 ξ + (n.choose 2 : ℝ) * E.W2 ξ := by
  obtain ⟨L, C, _, _, _, ht⟩ := actual_bump_tests b
  let p i := shiftedChebyshevTruncation (huangMultiplierA b) ξ i
  have hw (i : ℕ) : E.functional n (fun x => (p i).eval x) =
      E.W0 (fun x => (p i).eval x) + n * E.W1 (fun x => (p i).eval x) +
      (n.choose 2 : ℝ) * E.W2 (fun x => (p i).eval x) := by
    rw [E.polynomial_actual n hn, ← E.W0_polynomial, ← E.W1_polynomial, ← E.W2_polynomial]
    simpa only [polynomialTestInSpace_coe] using actual_first_correction_quadratic G H A n
      (polynomialTestInSpace b L C ht (Polynomial.X * p i))
  have h (i : ℕ) (hi : 1 ≤ i) :
      Tendsto (fun k => E.functional i (fun x => (p k).eval x)) atTop (𝓝 (E.functional i ξ)) := by
    simpa only [p, coefficientLinear_apply, ← E.polynomial i hi] using evaluate_limit E i hi ξ hξ.1
  have h1 := h 1 le_rfl
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have hh := h n hn
  simp_rw [hw] at hh
  exact tendsto_nhds_unique hh (((((h1.const_mul 3).sub (h2.const_mul 3)).add h3).add
    ((((h2.const_mul 3).sub (h1.const_mul 2)).sub h3).const_mul (n:ℝ))).add
      (((h3.sub (h2.const_mul 2)).add h1).const_mul (n.choose 2 : ℝ)))

theorem odd_measure (d : HuangPolynomialData G H A b)
    (ht : PointwiseOddTrace G H b d.length) :
    Nonempty (ExceptionalMeasureRepresentation E) := by
  let L := testEval E 3 (by decide) - (2 : ℝ) • testEval E 2 (by decide) + testEval E 1 le_rfl
  have hEval (φ : MultiplierTest) : L φ = E.W2 (testQuotient φ) := rfl
  have hPos (φ : MultiplierTest) (hφ : ∀ x : ℝ, 0 ≤ φ x) : 0 ≤ L φ := by
    rw [hEval]
    apply quadratic_top_nonnegative (E.W0 (testQuotient φ)) (E.W1 (testQuotient φ))
    intro n ho
    have hn : 1 ≤ n := by obtain ⟨k, hk⟩ := ho; omega
    rw [← evaluate_quadratic E n hn _ (testQuotient_exceptional φ
      (multiplier_test_exceptional φ))]
    exact odd_fixed_positive G H A b d ht E n ho _ (testQuotient_exceptional φ
      (multiplier_test_exceptional φ)) (fun x hx => div_nonneg (hφ x) hx.1)
  have hZero (φ : MultiplierTest)
      (h : ∀ x ∈ Icc 0 (huangMultiplierA b), testQuotient φ =ᶠ[𝓝 x] (fun _ => 0)) : L φ = 0 := by
    simp [L, testEval_zero E 1 le_rfl φ h, testEval_zero E 2 (by decide) φ h,
      testEval_zero E 3 (by decide) φ h]
  obtain ⟨η, hLoc, hReg, hSupp, hTest⟩ := supported_radon_of_positive_functional b L hPos hZero
  refine ⟨⟨η, hLoc, hReg, hSupp, ?_⟩⟩
  intro ξ hξ
  obtain ⟨φ, hφ, hQuot⟩ := exceptional_weighted_test ξ hξ
  have hh := hTest φ
  rw [hEval, hQuot, hφ] at hh
  exact hh

end WP.V5.Spectral.OriginalDetector
