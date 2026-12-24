import Papers.WP.Proof.Spectral.Chebyshev.BasisBounds
import Papers.WP.Proof.Spectral.MonomialCoefficients.CoefficientBound

noncomputable section
set_option autoImplicit false

open Set Polynomial
open scoped Polynomial

namespace WP.V5.Spectral

open MonomialCoefficients

private theorem iteratedDeriv_polynomial_eval (k : ℕ) (P : ℝ[X]) :
    iteratedDeriv k (fun x => P.eval x) = fun x => (Polynomial.derivative^[k] P).eval x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [Function.iterate_succ_apply']
    exact (Polynomial.derivative^[k] P).deriv

private theorem chebyshev_iterate_at_endpoint_le (d k : ℕ) :
    (Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ (d : ℤ))).eval 1 ≤ (d : ℝ) ^ (2 * k) := by
  let P := Polynomial.Chebyshev.T ℝ (d : ℤ)
  have h := Chebyshev.Classical.shifted_basis_derivative_le 2 (by norm_num) d k
    (x := 2) ⟨by norm_num, le_rfl⟩
  have hAffine : (fun y : ℝ => (P.comp (C (2 / (2 : ℝ)) * X - C 1)).eval y) =
      fun y => P.eval (y - 1) := by
    funext y
    simp [eval_comp]
  have hTranslate := iteratedDeriv_comp_sub_const k (fun y : ℝ => P.eval y) (1 : ℝ)
  rw [hAffine, hTranslate, iteratedDeriv_polynomial_eval] at h
  change (Polynomial.derivative^[k] P).eval 1 ≤ _
  exact (le_abs_self _).trans (by simpa only [div_self (show (2 : ℝ) ≠ 0 by norm_num),
    one_pow, one_mul, show (2 : ℝ) - 1 = 1 by norm_num] using h)

private theorem unit_interval_coefficient_individual_le (P : ℝ[X]) (d k : ℕ)
    (hdeg : P.natDegree ≤ d) (M : ℝ) (hM : 0 ≤ M)
    (hP : ∀ x ∈ Icc (0 : ℝ) 1, |P.eval x| ≤ M) :
    |P.coeff k| ≤ (2 * (d : ℝ) ^ 2) ^ k * M := by
  rcases eq_or_lt_of_le hM with hM₀ | hMpos
  · have hP₀ := polynomial_zero_of_zero_unit_bound P (by simpa only [← hM₀] using hP)
    simp [hP₀, ← hM₀]
  let q := M⁻¹ • P
  have hqDegree : q.natDegree ≤ d := (natDegree_smul_le M⁻¹ P).trans hdeg
  have hq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |q.eval x| ≤ 1 := by
    change |(M⁻¹ • P).eval x| ≤ 1
    rw [eval_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hMpos)]
    exact (mul_le_mul_of_nonneg_left (hP x hx) (inv_nonneg.mpr hM)).trans_eq
      (inv_mul_cancel₀ hMpos.ne')
  let r : ℝ[X] := q.comp (C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ))
  have hrDegree : r.natDegree ≤ d := affine_reflect_degree q d hqDegree
  have hr (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : |r.eval x| ≤ 1 := by
    have hx' : (-1 / 2 : ℝ) * x + 1 / 2 ∈ Icc 0 1 := by
      constructor <;> linarith [hx.1, hx.2]
    simpa only [r, eval_comp, eval_add, eval_mul, eval_C, eval_X] using hq _ hx'
  let T := Polynomial.Chebyshev.T ℝ (d : ℤ)
  have hTaylor : |(Polynomial.taylor 1 r).coeff k| ≤ (Polynomial.taylor 1 T).coeff k :=
    taylor_coeff_abs_le_Chebyshev hrDegree hr k
  have hNonneg : 0 ≤ (Polynomial.taylor 1 T).coeff k := (abs_nonneg _).trans hTaylor
  have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hT : (Polynomial.taylor 1 T).coeff k ≤ (d : ℝ) ^ (2 * k) := by
    calc
      _ ≤ (k.factorial : ℝ) * (Polynomial.taylor 1 T).coeff k :=
        le_mul_of_one_le_left hNonneg hf
      _ = (Polynomial.derivative^[k] T).eval 1 := (iterate_eval_eq_factorial_taylor_coeff T k).symm
      _ ≤ _ := chebyshev_iterate_at_endpoint_le d k
  have hqCoeff : |q.coeff k| ≤ (2 * (d : ℝ)^2)^k := by
    rw [coeff_abs_eq_reflected_taylor q k, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (hTaylor.trans hT) (by positivity)
  change |(M⁻¹ • P).coeff k| ≤ _ at hqCoeff
  rw [coeff_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hMpos)] at hqCoeff
  have h := mul_le_mul_of_nonneg_left hqCoeff hM
  rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul, mul_comm M] at h
  exact h

/-- An individual coefficient of the exact original polynomial at the zero
endpoint, with a power growing only polynomially in the original degree. -/
theorem polynomial_coefficient_interval_endpoint_le (P : ℝ[X]) (d k : ℕ)
    (hdeg : P.natDegree ≤ d) (a : ℝ) (ha : 0 < a) (M : ℝ) (hM : 0 ≤ M)
    (hP : ∀ x ∈ Icc 0 a, |P.eval x| ≤ M) :
    |P.coeff k| ≤ (2 / a * (d : ℝ) ^ 2) ^ k * M := by
  let q := P.comp (C a * X)
  have hAffDegree : (C a * X).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  have hqdeg : q.natDegree ≤ d := natDegree_comp_le.trans
    ((Nat.mul_le_mul_left _ hAffDegree).trans (by simpa using hdeg))
  have hq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |q.eval x| ≤ M := by
    have hx' : a * x ∈ Icc 0 a :=
      ⟨mul_nonneg ha.le hx.1, mul_le_of_le_one_right ha.le hx.2⟩
    simpa only [q, eval_comp, eval_mul, eval_C, eval_X] using hP _ hx'
  have h := unit_interval_coefficient_individual_le q d k hqdeg M hM hq
  change |(P.comp (C a * X)).coeff k| ≤ _ at h
  rw [comp_C_mul_X_coeff, abs_mul, abs_of_pos (pow_pos ha _)] at h
  calc
    |P.coeff k| ≤ ((2 * (d : ℝ)^2)^k * M) / a^k :=
      (le_div_iff₀ (pow_pos ha _)).2 (by simpa only [mul_comm (a^k)] using h)
    _ = (2 / a * (d : ℝ)^2)^k * M := by
      rw [mul_comm ((2 * (d : ℝ)^2)^k) M, mul_div_assoc, ← div_pow, mul_comm M]
      congr 2
      ring

end WP.V5.Spectral
