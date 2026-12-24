import Papers.WP.Proof.Analysis.GammaBinetProof
import Papers.WP.Proof.Analysis.GammaBinetRemainder
import Papers.WP.Proof.Analysis.WatsonExpansion

/-!
# The exact all-order positive-real Stirling remainder

Integrating the first-omitted Bernoulli bound for the Binet kernel gives the
sharp logarithmic remainder at every truncation order. The factorial moments
are simplified explicitly, preserving both the Bernoulli coefficient and
the complete positive-real domain.
-/

noncomputable section
namespace WP.Analysis
open Real MeasureTheory Set

private theorem binet_monomial_integrable (h : ℝ) (hh : 0 < h) (n : ℕ) :
    IntegrableOn (fun t : ℝ => exp (-h * t) * t ^ n) (Ioi 0) := by
  simpa only [sub_self, Real.rpow_zero, mul_one, neg_mul] using
    laplace_monomial_integrable 1 h (by norm_num) hh n

private theorem binet_monomial_integral (h : ℝ) (hh : 0 < h) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), exp (-h * t) * t ^ n) = (n.factorial : ℝ) / h ^ (n + 1) := by
  have he := laplace_monomial_integral 1 h (by norm_num) hh n
  simp only [sub_self, Real.rpow_zero, mul_one, ← neg_mul] at he
  have hG : Gamma (1 + (n : ℝ)) = (n.factorial : ℝ) := by
    rw [add_comm, Gamma_nat_eq_factorial]
  have hp : 1 + (n : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hG, hp, Real.rpow_natCast] at he
  simpa only [one_div, inv_pow, div_eq_mul_inv, mul_comm, one_mul, mul_one] using he

private theorem binet_factorial_ratio (k : ℕ) (hk : 1 ≤ k) (c x : ℝ) :
    (c / ((2 * k).factorial : ℝ)) * ((2 * k - 2).factorial : ℝ) / x ^ (2 * k - 1) =
      c / (((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) * x ^ (2 * k - 1)) := by
  have he : 2 * k = (2 * k - 2) + 2 := by omega
  have he1 : 2 * k - 1 = (2 * k - 2) + 1 := by omega
  rw [he1]
  conv_lhs => arg 1; arg 1; arg 2; rw [he, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hf : (((2 * k - 2).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hk0 : ((2 * k - 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hk1 : ((2 * k - 2 : ℕ) : ℝ) + 1 + 1 ≠ 0 := by positivity
  have heR : (2 : ℝ) * k = ((2 * k - 2 : ℕ) : ℝ) + 1 + 1 := by exact_mod_cast he
  rw [heR]
  field_simp

/-- The finite Taylor polynomial of the Binet kernel. -/
def gammaBinetPolynomial (K : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (K - 1),
    (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) * t ^ (2 * k - 2)

/-- Exact integration of the finite Binet polynomial, retaining the standard
Bernoulli normalization. -/
theorem gammaBinetPolynomial_laplace (K : ℕ) (h : ℝ) (hh : 0 < h) :
    IntegrableOn (fun t : ℝ => exp (-h * t) * gammaBinetPolynomial K t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), exp (-h * t) * gammaBinetPolynomial K t) =
        ∑ k ∈ Finset.Icc 1 (K - 1), (bernoulli (2 * k) : ℝ) /
          (((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) * h ^ (2 * k - 1)) := by
  have he : (fun t : ℝ => exp (-h * t) * gammaBinetPolynomial K t) =
      fun t : ℝ => ∑ k ∈ Finset.Icc 1 (K - 1),
        ((bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
          (exp (-h * t) * t ^ (2 * k - 2)) := by
    funext t
    unfold gammaBinetPolynomial
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hi : ∀ k ∈ Finset.Icc 1 (K - 1), IntegrableOn
      (fun t : ℝ => ((bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) *
        (exp (-h * t) * t ^ (2 * k - 2))) (Ioi 0) :=
    fun k _ => (binet_monomial_integrable h hh (2 * k - 2)).const_mul _
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [integral_const_mul, binet_monomial_integral h hh,
    show 2 * k - 2 + 1 = 2 * k - 1 by omega]
  rw [← mul_div_assoc]
  exact binet_factorial_ratio k hk1 _ h

/-- The precise first-omitted-term bound for the positive-real Stirling
expansion, at every order and for every positive argument. -/
theorem log_gamma_stirling_remainder_proved (K : ℕ) (hK : 1 ≤ K)
    (x : ℝ) (hx : 0 < x) :
    |log (Gamma x) - ((x - 1 / 2) * log x - x + log (2 * Real.pi) / 2 +
      ∑ k ∈ Finset.Icc 1 (K - 1), (bernoulli (2 * k) : ℝ) /
        (((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) * x ^ (2 * k - 1)))| ≤
      |(bernoulli (2 * K) : ℝ)| /
        (((2 * K : ℕ) : ℝ) * ((2 * K - 1 : ℕ) : ℝ) * x ^ (2 * K - 1)) := by
  let R (t : ℝ) := gammaBinetKernel t - gammaBinetPolynomial K t
  have hm : AEStronglyMeasurable R (volume.restrict (Ioi 0)) := by
    have : Measurable R := by dsimp [R, gammaBinetKernel, gammaBinetPolynomial]; fun_prop
    exact this.aestronglyMeasurable
  have hb := laplace_power_remainder_bound R (Ioi 0) measurableSet_Ioi (by rfl)
    1 x (|(bernoulli (2 * K) : ℝ)| / ((2 * K).factorial : ℝ)) (2 * K - 2)
    (by norm_num) hx (by positivity) hm (fun t ht => by
      simpa only [R, gammaBinetPolynomial, Real.norm_eq_abs] using
        abs_gammaBinetKernel_sub_sum_Icc_le K hK t ht)
  simp only [sub_self, Real.rpow_zero, mul_one, smul_eq_mul, Real.norm_eq_abs, ← neg_mul] at hb
  have hG : Gamma (1 + ((2 * K - 2 : ℕ) : ℝ)) = ((2 * K - 2).factorial : ℝ) := by
    rw [add_comm, Gamma_nat_eq_factorial]
  have hp : 1 + ((2 * K - 2 : ℕ) : ℝ) = ((2 * K - 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (2 * K - 2) = 2 * K - 1 by omega]
  rw [hG, hp, Real.rpow_natCast] at hb
  have hnorm : (|(bernoulli (2 * K) : ℝ)| / ((2 * K).factorial : ℝ)) *
      ((1 / x) ^ (2 * K - 1) * ((2 * K - 2).factorial : ℝ)) =
      |(bernoulli (2 * K) : ℝ)| /
        (((2 * K : ℕ) : ℝ) * ((2 * K - 1 : ℕ) : ℝ) * x ^ (2 * K - 1)) := by
    rw [div_pow, one_pow]
    rw [show (|(bernoulli (2 * K) : ℝ)| / ((2 * K).factorial : ℝ)) *
        (1 / x ^ (2 * K - 1) * ((2 * K - 2).factorial : ℝ)) =
      (|(bernoulli (2 * K) : ℝ)| / ((2 * K).factorial : ℝ)) *
        ((2 * K - 2).factorial : ℝ) / x ^ (2 * K - 1) by ring]
    exact binet_factorial_ratio K hK _ x
  rw [hnorm] at hb
  have hdiff : (∫ t in Ioi (0 : ℝ), exp (-x * t) * R t) =
      gammaBinetLaplace x - ∑ k ∈ Finset.Icc 1 (K - 1), (bernoulli (2 * k) : ℝ) /
        (((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) * x ^ (2 * k - 1)) := by
    dsimp only [R]
    simp_rw [mul_sub]
    rw [integral_sub (gammaBinetKernel_laplace_bound x hx).1
      (gammaBinetPolynomial_laplace K x hx).1, (gammaBinetPolynomial_laplace K x hx).2]
    rfl
  rw [hdiff, ← gammaStirlingLogError_eq_binet x hx] at hb
  simpa only [gammaStirlingLogError, logGammaMain, log_sqrt (by positivity : 0 ≤ 2 * Real.pi),
    sub_add_eq_sub_sub] using hb.2

end WP.Analysis
