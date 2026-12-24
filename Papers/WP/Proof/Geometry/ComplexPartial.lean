import Mathlib

/-! The genuine `(1,0)` part of real differentials on the complex plane. -/

noncomputable section
open scoped ComplexConjugate ContDiff

namespace WP.Geometry.ConformalChern

def complexPart (L : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  (1 / 2 : ℝ) • (L - Complex.I • L.comp (Complex.I • ContinuousLinearMap.id ℝ ℂ))

theorem complexPart_apply (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
    complexPart L v = (L v - Complex.I * L (Complex.I * v)) / 2 := by
  simp [complexPart, Complex.real_smul, div_eq_mul_inv]
  ring

theorem complexPart_I (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
    complexPart L (Complex.I * v) = Complex.I * complexPart L v := by
  simp only [complexPart_apply]
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg]
  ring_nf
  simp
  ring

theorem complexPart_complex_mul (L : ℂ →L[ℝ] ℂ) (c v : ℂ) :
    complexPart L (c * v) = c * complexPart L v := by
  have hc : c * v = c.re • v + c.im • (Complex.I * v) := by
    simp only [Complex.real_smul]
    rw [← mul_assoc, ← add_mul, Complex.re_add_im]
  rw [hc, map_add, map_smul, map_smul, complexPart_I]
  simp only [Complex.real_smul]
  rw [← mul_assoc, ← add_mul, Complex.re_add_im]

theorem complexPart_comp_mul (L : ℂ →L[ℝ] ℂ) (c : ℂ) :
    complexPart (L.comp (c • ContinuousLinearMap.id ℝ ℂ)) =
      (complexPart L).comp (c • ContinuousLinearMap.id ℝ ℂ) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [complexPart_apply, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [show c * (Complex.I * v) = Complex.I * (c * v) by ring]

theorem complexPart_real_sum (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    conj (complexPart (Complex.ofRealCLM.comp L) v) +
      complexPart (Complex.ofRealCLM.comp L) v = (L v : ℂ) := by
  simp only [complexPart_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

theorem complexPart_contDiff : ContDiff ℝ ∞ complexPart := by
  unfold complexPart
  exact (contDiff_id.sub ((contDiff_id.clm_comp contDiff_const).const_smul Complex.I)).const_smul (1 / 2 : ℝ)

def partialDifferential (f : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  complexPart (Complex.ofRealCLM.comp (fderiv ℝ f z))

theorem partialDifferential_apply (f : ℂ → ℝ) (z v : ℂ) :
    partialDifferential f z v =
      ((fderiv ℝ f z v : ℂ) - Complex.I * (fderiv ℝ f z (Complex.I * v) : ℂ)) / 2 :=
  complexPart_apply _ _

theorem partialDifferential_contDiff (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialDifferential f) :=
  complexPart_contDiff.comp (contDiff_const.clm_comp (hf.fderiv_right (by simp)))

end WP.Geometry.ConformalChern
