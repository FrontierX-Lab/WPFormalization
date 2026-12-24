import Papers.WP.Proof.Analysis.Painleve.GIKMPolarPowers
import Papers.WP.Proof.Analysis.Painleve.NativeLaplaceWatsonMoment

/-! Exact finite polynomial matching for the original actual PI function.
Every coefficient is identified from the actual recursions. -/
noncomputable section
namespace WP.Analysis.PainleveGIKMActual
open PainleveBorel WP.HigherOrder WP.External.PainleveAnalytic

lemma nativeTaylorPolynomial_succ (M : ℕ) (x : ℂ) :
    nativeTaylorPolynomial (M + 1) x = nativeTaylorPolynomial M x +
      (coefficient M : ℂ) * (M.factorial : ℂ) / x ^ (M + 1) := by
  exact Finset.sum_range_succ _ _

lemma nativeTaylorPolynomial_three (x : ℂ) : nativeTaylorPolynomial 3 x = 0 := by
  rcases coefficient_initial with ⟨h1,h2,_⟩
  simp [nativeTaylorPolynomial, Finset.sum_range_succ, coefficient_zero, h1, h2]

lemma nativeTaylorPolynomial_odd_step (N : ℕ) (x : ℂ) :
    nativeTaylorPolynomial (2 * (N + 1) + 1) x =
      nativeTaylorPolynomial (2 * N + 1) x +
        (nativeOddCoefficient (N + 1) : ℂ) / x ^ (2 * (N + 1)) := by
  rw [show 2 * (N + 1) + 1 = ((2 * N + 1) + 1) + 1 by omega,
    nativeTaylorPolynomial_succ, nativeTaylorPolynomial_succ,
    coefficient_even (2 * N + 1 + 1) (by omega)]
  simp only [Rat.cast_zero, zero_mul, zero_div, add_zero]
  congr 1
  unfold nativeOddCoefficient integratedCoefficient
  push_cast
  rw [show 2 * (N + 1) - 1 = 2 * N + 1 by omega,
    show 2 * (N + 1) = 2 * N + 1 + 1 by omega]

def nativePIApproximation (N : ℕ) (x : ℂ) : ℂ :=
  (nativeTaylorPolynomial (2 * N + 1) x + 1 - 4 / (25 * x ^ 2)) *
    PainleveRotatedNative.fifthRoot quarterBranch x ^ 2

lemma nativePIApproximation_succ (N : ℕ) (x : ℂ) :
    nativePIApproximation (N + 1) x = nativePIApproximation N x +
      (nativeOddCoefficient (N + 1) : ℂ) / x ^ (2 * (N + 1)) *
        PainleveRotatedNative.fifthRoot quarterBranch x ^ 2 := by
  unfold nativePIApproximation
  rw [nativeTaylorPolynomial_odd_step]
  ring

lemma nativeOdd_monomial_eq_PI (g : ℕ) (hg : 2 ≤ g) (t φ : ℝ) (ht : 0 < t)
    (hlo : -6 * Real.pi / 5 < φ) (hhi : φ < 2 * Real.pi / 5) :
    (nativeOddCoefficient g : ℂ) / inversePolar t φ ^ (2 * g) *
      PainleveRotatedNative.fifthRoot quarterBranch (inversePolar t φ) ^ 2 =
        (zeroInstantonCoefficient g : ℂ) * polarPower t φ (1 / 2 - 5 * (g : ℝ) / 2) := by
  have hc : (nativeOddCoefficient g : ℂ) = (zeroInstantonCoefficient g : ℂ) *
      (PainleveRotatedNative.action : ℂ) ^ (2 * g) := by
    change ((coefficient (2 * g - 1) * ((2 * g - 1).factorial : ℚ) : ℚ) : ℂ) = _
    push_cast
    exact coefficient_odd_factorial_eq_PI hg
  rw [hc, mul_div_assoc, mul_assoc, scaled_native_monomial g t φ ht hlo hhi]

lemma nativePIApproximation_one (t φ : ℝ) (ht : 0 < t)
    (hlo : -6 * Real.pi / 5 < φ) (hhi : φ < 2 * Real.pi / 5) :
    nativePIApproximation 1 (inversePolar t φ) =
      algebraicPolynomial zeroInstantonCoefficient 1 t φ := by
  have hg1 := scaled_native_monomial 1 t φ ht hlo hhi
  norm_num [← Complex.ofReal_pow, PainleveRotatedNative.action_sq] at hg1
  have h1 : (-4 / (25 * inversePolar t φ ^ 2)) *
      PainleveRotatedNative.fifthRoot quarterBranch (inversePolar t φ) ^ 2 =
        (-1 / 48 : ℂ) * polarPower t φ (-2) := by
    rw [← hg1]
    ring
  unfold nativePIApproximation
  norm_num only [show 2 * (1 : ℕ) + 1 = 3 by omega,
    nativeTaylorPolynomial_three, zero_add]
  rw [sub_mul, one_mul]
  have he : -(4 / (25 * inversePolar t φ ^ 2) *
      PainleveRotatedNative.fifthRoot quarterBranch (inversePolar t φ) ^ 2) =
        (-1 / 48 : ℂ) * polarPower t φ (-2) := by
    simpa only [neg_div, neg_mul] using h1
  rw [sub_eq_add_neg, he, fifthRoot_inversePolar_square t φ ht hlo hhi]
  unfold algebraicPolynomial
  norm_num [Finset.sum_range_succ, he]

/-- The finite polynomial is the original GIKM polynomial, for every N≥1,
with the original unwrapped polar argument. N=0 is treated separately below. -/
theorem nativePIApproximation_eq_original (N : ℕ) (hN : 1 ≤ N) (t φ : ℝ) (ht : 0 < t)
    (hlo : -6 * Real.pi / 5 < φ) (hhi : φ < 2 * Real.pi / 5) :
    nativePIApproximation N (inversePolar t φ) =
      algebraicPolynomial zeroInstantonCoefficient N t φ := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hn : N = 0
    · subst N
      exact nativePIApproximation_one t φ ht hlo hhi
    have hn1 : 1 ≤ N := by omega
    rw [nativePIApproximation_succ, ih hn1,
      nativeOdd_monomial_eq_PI (N + 1) (by omega) t φ ht hlo hhi]
    unfold algebraicPolynomial
    exact (Finset.sum_range_succ _ (N + 1)).symm

lemma algebraicPolynomial_one_sub_zero_bound (t φ : ℝ) (ht : 0 < t) :
    ‖algebraicPolynomial zeroInstantonCoefficient 1 t φ -
      algebraicPolynomial zeroInstantonCoefficient 0 t φ‖ ≤ Real.rpow t (-2) := by
  have he : algebraicPolynomial zeroInstantonCoefficient 1 t φ -
      algebraicPolynomial zeroInstantonCoefficient 0 t φ =
        (-1 / 48 : ℂ) * polarPower t φ (-2) := by
    norm_num [algebraicPolynomial, Finset.sum_range_succ]
  rw [he, norm_mul, polarPower_norm t φ (-2) ht]
  norm_num
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

end WP.Analysis.PainleveGIKMActual
