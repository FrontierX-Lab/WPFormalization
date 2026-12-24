import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-! The finite beta/Catalan algebra for the actual Bessel Volterra equation. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open Set MeasureTheory

lemma monomial_interval_convolution (p q:ℕ) (θ:ℝ) (hθ:0≤θ) :
    (∫ t:ℝ in 0..θ, (t:ℂ)^p*((θ-t:ℝ):ℂ)^q)=
      ((p.factorial:ℂ)*(q.factorial:ℂ)/((p+q+1).factorial:ℂ))*(θ:ℂ)^(p+q+1) := by
  by_cases hzero:θ=0
  · subst θ
    simp only [intervalIntegral.integral_same,Complex.ofReal_zero,
      zero_pow (by omega : p+q+1≠0),mul_zero]
  have hpos:0<θ:=lt_of_le_of_ne hθ (Ne.symm hzero)
  have hs:0<((p:ℂ)+1).re := by simp only [Complex.add_re,Complex.natCast_re,Complex.one_re];positivity
  have ht:0<((q:ℂ)+1).re := by simp only [Complex.add_re,Complex.natCast_re,Complex.one_re];positivity
  have hbeta:=Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht
  rw [Complex.Gamma_nat_eq_factorial,Complex.Gamma_nat_eq_factorial,
    show (p:ℂ)+1+((q:ℂ)+1)=((p+q+1:ℕ):ℂ)+1 by push_cast;ring,
    Complex.Gamma_nat_eq_factorial] at hbeta
  have hB : Complex.betaIntegral ((p:ℂ)+1) ((q:ℂ)+1)=
      (p.factorial:ℂ)*(q.factorial:ℂ)/((p+q+1).factorial:ℂ) := by
    apply (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero (p+q+1):
      ((p+q+1).factorial:ℂ)≠0)).mpr
    exact (mul_comm _ _).trans hbeta.symm
  have hi:=Complex.betaIntegral_scaled ((p:ℂ)+1) ((q:ℂ)+1) hpos
  rw [show (p:ℂ)+1+((q:ℂ)+1)-1=((p+q+1:ℕ):ℂ) by push_cast;ring] at hi
  simp only [add_sub_cancel_right,Complex.cpow_natCast,hB] at hi
  rw [mul_comm] at hi
  simpa only [Complex.ofReal_sub] using hi

lemma catalan_real_factorial (n:ℕ) :
    (catalan n:ℝ)=((2*n).factorial:ℝ)/((n.factorial:ℝ)*((n+1).factorial:ℝ)) := by
  have hc : (n+1:ℝ)*(catalan n:ℝ)=((2*n).choose n:ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hn:n≤2*n:=by omega
  have hb : ((2*n).choose n:ℝ)*(n.factorial:ℝ)*(n.factorial:ℝ)=((2*n).factorial:ℝ) := by
    have hh:=Nat.choose_mul_factorial_mul_factorial hn
    rw [show 2*n-n=n by omega] at hh
    exact_mod_cast hh
  apply (eq_div_iff (by positivity : (n.factorial:ℝ)*((n+1).factorial:ℝ)≠0)).mpr
  rw [Nat.factorial_succ]
  push_cast
  linear_combination (n.factorial:ℝ)^2*hc+hb

end WP.V5.Brownian.BC.CoefficientRoot
