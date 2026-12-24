import Papers.WP.Proof.HigherOrder.Extraction
import Mathlib.NumberTheory.BernoulliPolynomials

noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

def affineStirlingSeries (a : ℚ) : Series := -poissonStirlingLog+gammaRatioLog a

def linearLogSeries (b : ℝ) : Series := finiteLog (1+C b*PowerSeries.X)

lemma bernoulliPolynomialValue_eq_eval (n : ℕ) (a : ℚ) :
    bernoulliPolynomialValue n a = (Polynomial.bernoulli n).eval a := by
  simp only [bernoulliPolynomialValue, Polynomial.bernoulli, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma bernoulliPolynomialValue_add_one (n : ℕ) (a : ℚ) :
    bernoulliPolynomialValue n (a+1) = bernoulliPolynomialValue n a+(n:ℚ)*a^(n-1) := by
  simp only [bernoulliPolynomialValue_eq_eval]
  simpa only [add_comm a 1] using Polynomial.bernoulli_eval_one_add n a

lemma bernoulliPolynomialValue_zero (n : ℕ) : bernoulliPolynomialValue n 0 = bernoulli n := by
  rw [bernoulliPolynomialValue_eq_eval, Polynomial.bernoulli_eval_zero]

lemma linearLogSeries_coeff (b : ℝ) (n : ℕ) :
    PowerSeries.coeff n (linearLogSeries b) =
      if n = 0 then 0 else (-1:ℝ)^(n+1)*b^n/(n:ℝ) := by
  simp only [linearLogSeries,finiteLog,PowerSeries.coeff_mk]
  have hp (j : ℕ) : PowerSeries.coeff n (((1+C b*PowerSeries.X:Series)-1)^j) =
      if n = j then b^j else 0 := by
    simp only [add_sub_cancel_left, mul_pow, ←map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp_all
  simp_rw [hp]
  by_cases hn : n = 0
  · subst n; simp
  · rw [ite_eq_right hn, Finset.sum_eq_single n]
    · simp
    · intro j _ hj
      simp only [ite_eq_right (Ne.symm hj), mul_zero, zero_div]
    · intro hnot
      exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))

lemma affineStirlingSeries_step (a : ℚ) :
    affineStirlingSeries (a+1) = affineStirlingSeries a+linearLogSeries (a:ℝ) := by
  ext n
  by_cases hn : n = 0
  · subst n
    simp [affineStirlingSeries, linearLogSeries]
  · have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    have hn1R : (n:ℝ)+1 ≠ 0 := by positivity
    have hb : (bernoulliPolynomialValue (n+1) (a+1):ℝ) =
        (bernoulliPolynomialValue (n+1) a:ℝ)+((n:ℝ)+1)*(a:ℝ)^n := by
      have he := congrArg (fun q : ℚ => (q:ℝ)) (bernoulliPolynomialValue_add_one (n+1) a)
      simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Nat.cast_add, Nat.cast_one,
        Nat.add_sub_cancel, Rat.cast_pow, Rat.cast_one] using he
    simp only [affineStirlingSeries,map_add,map_neg,gammaRatioLog,PowerSeries.coeff_mk,ite_eq_right hn,
      linearLogSeries_coeff]
    rw [hb]
    field_simp
    ring

lemma affineStirlingSeries_coeff (a : ℚ) (n : ℕ) :
    PowerSeries.coeff n (affineStirlingSeries a) =
      if n = 0 then 0 else (-1:ℝ)^(n+1)*(bernoulliPolynomialValue (n+1) a:ℝ)/((n:ℝ)*(n+1)) := by
  by_cases hn : n = 0
  · subst n
    simp [affineStirlingSeries,poissonStirlingLog]
  · rw [ite_eq_right hn]
    simp only [affineStirlingSeries,map_add,map_neg,poissonStirlingLog,gammaRatioLog,
      PowerSeries.coeff_mk,ite_eq_right hn, bernoulliPolynomialValue_zero]
    by_cases ho : Odd n
    · rw [ite_eq_left ho]
      have he : Even (n+1) := ho.add_odd odd_one
      rw [he.neg_one_pow]
      ring
    · rw [ite_eq_right ho]
      have he : Even n := Nat.not_odd_iff_even.mp ho
      have hb := bernoulli_eq_zero_of_odd (he.add_odd odd_one) (by omega : 1 < n+1)
      rw [hb, Rat.cast_zero]
      simp

end WP.HigherOrder.V5
