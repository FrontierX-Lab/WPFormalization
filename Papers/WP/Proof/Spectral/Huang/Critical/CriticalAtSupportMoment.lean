import Papers.WP.Proof.Spectral.Huang.Critical.CriticalAtSupportMonomial
import Papers.WP.Proof.Spectral.Huang.Sublinear.FirstMomentAtSupport
import Papers.WP.Proof.RandomGeometry.BoltzmannWpMixtureDefinitions

/-! The critical base moment with no lower bound on the number of punctures.
The genus threshold in the expectation is independent of the polynomial degree. -/

noncomputable section
set_option autoImplicit false

universe u v w

namespace WP.V5.Spectral.NormalSourceMean

open WP WP.External Real MeasureTheory Polynomial Set Filter
open CriticalMeanProof DetectorProof CriticalCountProof SharpFirstMoment PositiveBudgets
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

set_option maxHeartbeats 1100000 in
-- The base term specializes the same monomial bound to q = 2 and j = 1.
private theorem critical_base_at_length {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (b : HuangBump) (L Z : ℝ) (hL : 0 < L) (hZ : 0 ≤ Z)
    (htests : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) Z)
    (M : ℝ) (hM : 0 < M) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ g : ℕ in atTop, ∀ n : ℕ, (n + 1 : ℝ) ≤ M * sqrt g →
      |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) L -
        huangLeadingOrbital (huangConvolutionTest b 1)| ≤
          ((K * 2 : ℕ) : ℝ) ^ (K * 2) * ((n + 1 : ℝ) ^ 2 / g) ∧
      ((K * 2 : ℕ) : ℝ) ^ (K * 2) * ((n + 1 : ℝ) ^ 2 / g) ≤ (g : ℝ) := by
  obtain ⟨θ, hθ, K, hK, hmono⟩ := critical_monomial_at_length G H A B W D b M L Z hM hL hZ htests
  refine ⟨K, hK, ?_⟩
  have hs := (tendsto_natCast_atTop_atTop :
    Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop).eventually
    ((tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop ((L + 2) * 2)))
  have hl := (tendsto_natCast_atTop_atTop :
    Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop).eventually
    (eventually_ge_atTop (M ^ 2 * (((K * 2 : ℕ) : ℝ) ^ (K * 2))))
  filter_upwards [hmono, hs, hl, eventually_ge_atTop 1] with g hmg hsg hlg hg
  intro n hn
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hsq : (n + 1 : ℝ) ^ 2 ≤ M ^ 2 * g := by
    have hh : (n + 1 : ℝ) ^ 2 ≤ (M * sqrt g) ^ 2 := by gcongr
    nlinarith [sq_sqrt hg0.le]
  have hscale : (n + 1 : ℝ) ^ 2 / (g : ℝ) ≤ M ^ 2 := (div_le_iff₀ hg0).mpr hsq
  have hm := hmg n 2 1 (by norm_num) (by norm_num) (by norm_num) hn hsg
  simp only [Nat.reduceSub, Nat.cast_one, one_mul, pow_one] at hm
  simp only [huangOrbitalRemainder, Finset.Icc_eq_empty (by decide : ¬1 ≤ (0 : ℕ)),
    Finset.sum_empty, sub_zero] at hm
  refine ⟨hm.trans_eq (by ring), ?_⟩
  calc
    _ ≤ (((K * 2 : ℕ) : ℝ) ^ (K * 2)) * M ^ 2 :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ ≤ (g : ℝ) := by nlinarith

section

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
    (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (W : WP.V5.Local.WPSource.ClassicalWPSource B)
    (b : HuangBump) (L Z : ℝ) (hL : 0 < L) (hZ : 0 ≤ Z)
    (htests : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) Z)

set_option maxHeartbeats 2000000 in
-- Verify the full trace at the supplied support length and degree.
include hL hZ htests in
private theorem critical_trace_expectation
    (g n Q : ℕ) (hg : 3 ≤ g) [IsProbabilityMeasure (wpProbability G g n)]
    (p : Polynomial ℝ) (hdeg : (Polynomial.X * p).natDegree ≤ Q) :
    Integrable (fun X => actualTrace A B W g n (by unfold Stable; omega) X b Q p L)
      (wpProbability G g n) ∧
    (∫ X, actualTrace A B W g n (by unfold Stable; omega) X b Q p L ∂wpProbability G g n) =
      (surfaceArea g n - (n : ℝ) / truncationHeight L Q) * identityTerm b p +
      (n : ℝ) * parabolicTerm b p L Q +
      huangOrbitalExpectation G H g n (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * L) := by
  have ht := polynomial_test_admissible b L Z hL.le hZ htests (Polynomial.X * p) Q hdeg
  have ho := A.orbital_integrable g n hg _ _ _ ht
  have he (X : G.Moduli g n (fun _ => 0)) :
      actualTrace A B W g n (by unfold Stable; omega) X b Q p L =
      (surfaceArea g n - (n : ℝ) / truncationHeight L Q) * identityTerm b p +
      (n : ℝ) * parabolicTerm b p L Q +
      huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * L) :=
    WP.V5.AmbientSpectral.actual_original_geometric_trace A.ambient B W g n
      (by unfold Stable; omega) X b L Z hL.le hZ htests Q p hdeg
  simp_rw [he]
  refine ⟨(integrable_const _).add ho, ?_⟩
  rw [integral_add (integrable_const _) ho, integral_const, probReal_univ, one_smul]
  rfl

set_option maxHeartbeats 2000000 in
-- Verify the full trace at the supplied support length and degree.
include hL hZ htests in
private theorem critical_trace_bound
    (I bf : ℝ) (hI : 0 ≤ I) (hbf : 0 ≤ bf)
    (hid : |identityTerm b 1| ≤ I)
    (hpar : ∀ Q : ℕ, 1 ≤ Q → |parabolicTerm b 1 L Q| ≤ bf * (Q : ℝ))
    (g n Q : ℕ) (hg : 3 ≤ g) (hng : n ≤ g) (hQ : 1 ≤ Q)
    [IsProbabilityMeasure (wpProbability G g n)]
    (hbase : |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) L -
      huangLeadingOrbital (huangConvolutionTest b 1)| ≤ (g : ℝ)) :
    Integrable (fun X => actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 L)
      (wpProbability G g n) ∧
    (∫ X, actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 L
      ∂wpProbability G g n) ≤ firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q) := by
  have hdeg : (Polynomial.X * (1 : Polynomial ℝ)).natDegree ≤ Q := by simpa using hQ
  have hfull := critical_trace_expectation G H A B W b L Z hL hZ htests g n Q hg 1 hdeg
  refine ⟨hfull.1, ?_⟩
  have hgR : (3 : ℝ) ≤ g := by exact_mod_cast hg
  have hngR : (n : ℝ) ≤ g := by exact_mod_cast hng
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hL0 := hL.le
  have hY := truncationHeight_ge_one L Q hL0
  have harea := removed_area_source_bound g n hg (truncationHeight L Q) hY
  have harea6 : surfaceArea g n - (n : ℝ) / truncationHeight L Q ≤
      6 * Real.pi * (g : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hngR (by positivity : 0 ≤ 2 * Real.pi)]
  have hi : (surfaceArea g n - (n : ℝ) / truncationHeight L Q) * identityTerm b 1 ≤
      6 * Real.pi * (g : ℝ) * I := by
    calc
      _ ≤ |surfaceArea g n - (n : ℝ) / truncationHeight L Q| * |identityTerm b 1| := by
        rw [← abs_mul]
        exact le_abs_self _
      _ ≤ (6 * Real.pi * (g : ℝ)) * I := by
        rw [abs_of_nonneg harea.1]
        exact mul_le_mul harea6 hid (abs_nonneg _) (by positivity)
  have hp : (n : ℝ) * parabolicTerm b 1 L Q ≤ (n : ℝ) * bf * Q := by
    have hh := (le_abs_self (parabolicTerm b 1 L Q)).trans (hpar Q hQ)
    nlinarith [mul_le_mul_of_nonneg_left hh hn0]
  have hQL : L ≤ (Q : ℝ) * L := by
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    exact le_mul_of_one_le_left hL0 hQ1
  have ht := htests 1 (by omega)
  simp only [Nat.cast_one, one_mul] at ht
  have hcut := orbital_expectation_cutoff_mono G H g n (huangConvolutionTest b 1)
    L ((Q : ℝ) * L) hQL ht.2.2.2.2.2
  have hf : huangPolynomialTest b (Polynomial.X * (1 : Polynomial ℝ)) =
      huangConvolutionTest b 1 := by
    simpa only [mul_one, pow_one] using polynomialTest_X_pow b 1
  have horb : huangOrbitalExpectation G H g n
      (huangPolynomialTest b (Polynomial.X * (1 : Polynomial ℝ))) ((Q : ℝ) * L) ≤
      6 * huangMultiplierA b + (g : ℝ) := by
    rw [hf, ← hcut]
    linarith [(abs_le.mp hbase).2,
      (le_abs_self (huangLeadingOrbital (huangConvolutionTest b 1))).trans
      (leading_base_bound b)]
  let T := (g : ℝ) + (n : ℝ) * Q
  have hb := linear_degree_budget g n Q hg hQ
  have ha0 : 0 ≤ huangMultiplierA b := by linarith [bump_multiplier_gt_one b]
  have h1 : 6 * Real.pi * (g : ℝ) * I ≤ (6 * Real.pi * I) * T := by
    dsimp only [T]
    nlinarith [mul_le_mul_of_nonneg_left hb.2.1 (by positivity : 0 ≤ 6 * Real.pi * I)]
  have h2 : (n : ℝ) * bf * Q ≤ bf * T := by
    dsimp only [T]
    nlinarith [mul_le_mul_of_nonneg_left hb.2.2 hbf]
  have h3 : 6 * huangMultiplierA b ≤ (6 * huangMultiplierA b) * T := by
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left hb.1 (show 0 ≤ 6 * huangMultiplierA b by positivity))
  rw [hfull.2]
  dsimp only [firstMomentConstant]
  change _ ≤ (1 + 6 * huangMultiplierA b + 6 * Real.pi * I + bf) * T
  nlinarith [hb.2.1]

end

set_option maxHeartbeats 2000000 in
-- Both expectation and absolute integrability are for the physical joint family.
/-- The q = 2 estimate, first moment, and polynomial integrability on the
full critical window. The constants I and bf are fixed before M. -/
theorem critical_first_moment_at_support {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (b : HuangBump) (L : ℝ) (hL : 0 < L)
    (hsupp : tsupport (huangBumpConvolution b) ⊆ Icc (-L) L) :
    ∃ I bf : ℝ, 0 ≤ I ∧ 0 ≤ bf ∧
      (∀ p : Polynomial ℝ, |identityTerm b p| ≤ I * realPolynomialNorm p) ∧
      (∀ Q : ℕ, 1 ≤ Q → |parabolicTerm b 1 L Q| ≤ bf * (Q : ℝ)) ∧
      ∀ M : ℝ, 0 < M → ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ g : ℕ in atTop, ∃ hg : 3 ≤ g,
        ∀ n : ℕ, (n + 1 : ℝ) ≤ M * sqrt g →
        IsProbabilityMeasure (wpProbability G g n) ∧
        |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) L -
          huangLeadingOrbital (huangConvolutionTest b 1)| ≤
            ((K * 2 : ℕ) : ℝ) ^ (K * 2) * ((n + 1 : ℝ) ^ 2 / g) ∧
        ((K * 2 : ℕ) : ℝ) ^ (K * 2) * ((n + 1 : ℝ) ^ 2 / g) ≤ (g : ℝ) ∧
        ∀ Q : ℕ, 1 ≤ Q →
          (Integrable (fun X => actualTrace A B W g n (by unfold Stable; omega) X b Q 1 L)
            (wpProbability G g n) ∧
          (∫ X, actualTrace A B W g n (by unfold Stable; omega) X b Q 1 L
            ∂wpProbability G g n) ≤ firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q)) ∧
          ∀ p : Polynomial ℝ, (Polynomial.X * p).natDegree ≤ Q →
            Integrable (fun X => actualTrace A B W g n (by unfold Stable; omega) X b Q p L)
              (wpProbability G g n) ∧
            Integrable (fun X => huangPrimitiveOrbital H X
              (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * L)) (wpProbability G g n) := by
  obtain ⟨Z, hZ, htests⟩ := convolution_bounds_at_length b L hL hsupp
  obtain ⟨I, hI, hscalar⟩ := ActualTraceDeterministic.original_abel_identity_bound b
  obtain ⟨bf, hbf, hpar⟩ := base_parabolic_at_length b L hL
  obtain ⟨N, hN⟩ := WP.BoltzmannWp.wpProbability_probability_eventually P G
  refine ⟨I, bf, hI, hbf, hscalar, hpar, ?_⟩
  intro M hM
  obtain ⟨K, hK, hBase⟩ := critical_base_at_length G H A B W D b L Z hL hZ htests M hM
  have hSize : ∀ᶠ g : ℕ in atTop, M ^ 2 ≤ (g : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (M ^ 2))
  refine ⟨K, hK, ?_⟩
  filter_upwards [hBase, hSize, eventually_ge_atTop 3, eventually_ge_atTop N] with g hBa hS hg hgN
  refine ⟨hg, ?_⟩
  intro n hn
  have hsqrt : M ≤ sqrt (g : ℝ) := by
    rw [← sqrt_sq hM.le]
    exact sqrt_le_sqrt hS
  have hng : n ≤ g := by
    have hh := hn.trans (mul_le_mul_of_nonneg_right hsqrt (sqrt_nonneg (g : ℝ)))
    rw [← pow_two, sq_sqrt (Nat.cast_nonneg g)] at hh
    exact_mod_cast (show (n : ℝ) ≤ g by linarith)
  let hprob := hN g hgN n
  obtain ⟨hbase, hscale⟩ := hBa n hn
  refine ⟨hprob, hbase, hscale, ?_⟩
  intro Q hQ
  have hid : |identityTerm b 1| ≤ I := by
    simpa only [realPolynomialNorm_one, mul_one] using hscalar 1
  have hmoment := critical_trace_bound G H A B W b L Z hL hZ htests I bf hI hbf hid hpar
    g n Q hg hng hQ (hbase.trans hscale)
  refine ⟨hmoment, ?_⟩
  intro p hp
  have ht := polynomial_test_admissible b L Z hL.le hZ htests (Polynomial.X * p) Q hp
  exact ⟨(critical_trace_expectation G H A B W b L Z hL hZ htests g n Q hg p hp).1,
    A.orbital_integrable g n hg _ _ _ ht⟩

end WP.V5.Spectral.NormalSourceMean
