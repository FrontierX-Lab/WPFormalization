import Papers.WP.Proof.Analysis.Painleve.Borel.ActualLaplaceIntegrability
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact complex exponential moments on the right half-plane, proved by the
actual forward-convolution integral formula. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set MeasureTheory

lemma complexNatPow_exp_integrable (n : ℕ) {a : ℂ} (ha : 0<a.re) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^n*Complex.exp (-a*(t:ℂ))) (Ioi 0) := by
  apply (integrableOn_natPow_exp_neg_mul n ha).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [norm_mul, norm_pow, Complex.norm_of_nonneg ht.le, Complex.norm_exp,
    Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact le_rfl

lemma complexNatPow_intervalIntegral (n : ℕ) (t : ℝ) :
    (∫ s : ℝ in 0..t, (s:ℂ)^n)=(t:ℂ)^(n+1)/((n:ℂ)+1) := by
  have he := intervalIntegral.integral_ofReal (f := fun s : ℝ => s^n) (a := 0) (b := t) (μ := volume)
  simpa only [Complex.ofReal_pow, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one] using he

lemma complexExp_forward_monomial (n : ℕ) (a : ℂ) (t : ℝ) :
    (∫ s : ℝ in 0..t,
      ((s:ℂ)^n*Complex.exp (-a*(s:ℂ)))*Complex.exp (-a*((t-s:ℝ):ℂ)))=
      ((t:ℂ)^(n+1)*Complex.exp (-a*(t:ℂ)))/((n:ℂ)+1) := by
  calc
    _ = ∫ s : ℝ in 0..t, (s:ℂ)^n*Complex.exp (-a*(t:ℂ)) := by
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    _ = (∫ s : ℝ in 0..t, (s:ℂ)^n)*Complex.exp (-a*(t:ℂ)) :=
      intervalIntegral.integral_mul_const _ _
    _ = _ := by rw [complexNatPow_intervalIntegral]; ring

lemma complexExp_monomial_moment (n : ℕ) {a : ℂ} (ha : 0<a.re) :
    (∫ t : ℝ in Ioi 0, (t:ℂ)^n*Complex.exp (-a*(t:ℂ)))=
      (n.factorial:ℂ)/a^(n+1) := by
  have ha0 : a≠0 := by intro he; simp [he] at ha
  induction n with
  | zero =>
      simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
        Nat.zero_add, pow_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        neg_div_neg_eq] using integral_exp_mul_complex_Ioi (a := -a) (by simpa using ha) 0
  | succ n ih =>
      have hm := integral_posConvolution (complexNatPow_exp_integrable n ha)
        (integrableOn_exp_mul_complex_Ioi (a := -a) (by simpa using ha) 0)
        (ContinuousLinearMap.mul ℝ ℂ)
      simp only [ContinuousLinearMap.mul_apply', complexExp_forward_monomial] at hm
      rw [integral_div, ih] at hm
      have he : (∫ t : ℝ in Ioi 0, Complex.exp (-a*(t:ℂ)))=1/a := by
        simpa using integral_exp_mul_complex_Ioi (a := -a) (by simpa using ha) 0
      rw [he] at hm
      have hn : (n:ℂ)+1≠0 := by exact_mod_cast (show n+1≠0 by omega)
      apply (div_eq_iff hn).mp at hm
      rw [hm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
      ring

end WP.Analysis.PainleveBorel
