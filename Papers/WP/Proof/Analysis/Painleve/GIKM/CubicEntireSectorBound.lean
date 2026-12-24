import Mathlib.Analysis.Complex.PhragmenLindelof
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSpectralConeInverse

/-! Phragmén–Lindelöf for an entire cubic-growth function on a narrow physical sector. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveCauchyActual

open Asymptotics Complex Filter Set PainleveSpectralConeActual
open scoped Topology

/-- Two spectral rays separated by less than `π / 3` control the intervening closed
sector for an entire function with cubic exponential growth. -/
theorem norm_entire_le_on_spectralRay_of_cubic_growth {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) {A B C α β : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hGrowth : ∀ z, ‖F z‖ ≤ A * Real.exp (B * (1 + ‖z‖) ^ 3))
    (hαβ : α < β) (hWidth : β - α < Real.pi / 3)
    (hα : ∀ r ≥ (0 : ℝ), ‖F (spectralConeRay r α)‖ ≤ C)
    (hβ : ∀ r ≥ (0 : ℝ), ‖F (spectralConeRay r β)‖ ≤ C)
    {θ r : ℝ} (hθ : θ ∈ Icc α β) (hr : 0 ≤ r) : ‖F (spectralConeRay r θ)‖ ≤ C := by
  by_cases hzero : r = 0
  · subst r
    simpa only [spectralConeRay, ofReal_zero, zero_mul] using hα 0 le_rfl
  have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm hzero)
  let G := F ∘ exp
  have hG : Differentiable ℂ G := hF.comp differentiable_exp
  have hExponent : (3 : ℝ) < Real.pi / (β - α) :=
    (lt_div_iff₀ (sub_pos.mpr hαβ)).mpr (by linarith)
  have hGrowthG : G =O[comap (_root_.abs ∘ re) atTop ⊓ 𝓟 (im ⁻¹' Ioo α β)]
      fun z => Real.exp (8 * B * Real.exp (3 * |z.re|)) := by
    refine isBigO_of_le' _ (c := A) fun z => ?_
    change ‖F (exp z)‖ ≤ A * ‖Real.exp (8 * B * Real.exp (3 * |z.re|))‖
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply (hGrowth (exp z)).trans
    apply mul_le_mul_of_nonneg_left _ hA
    apply Real.exp_le_exp.mpr
    rw [norm_exp]
    have hOne : 1 ≤ Real.exp |z.re| := Real.one_le_exp (abs_nonneg _)
    have hExp : Real.exp z.re ≤ Real.exp |z.re| := Real.exp_le_exp.mpr (le_abs_self _)
    have hR : 1 + Real.exp z.re ≤ 2 * Real.exp |z.re| := by linarith only [hOne, hExp]
    have hP := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + Real.exp z.re) hR 3
    rw [mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num, ← Real.exp_nat_mul] at hP
    have h := mul_le_mul_of_nonneg_left hP hB
    push_cast at h
    nlinarith only [h]
  have hRay (z : ℂ) : exp z = spectralConeRay (Real.exp z.re) z.im := by
    rw [← re_add_im z, exp_add, spectralConeRay, ← ofReal_exp]
    simp [mul_comm I]
  have hb (z : ℂ) (hz : z.im = α) : ‖G z‖ ≤ C := by
    change ‖F (exp z)‖ ≤ _
    rw [hRay z, hz]
    exact hα _ (Real.exp_pos _).le
  have ht (z : ℂ) (hz : z.im = β) : ‖G z‖ ≤ C := by
    change ‖F (exp z)‖ ≤ _
    rw [hRay z, hz]
    exact hβ _ (Real.exp_pos _).le
  let w : ℂ := (Real.log r : ℂ) + (θ : ℂ) * I
  have hwR : w.re = Real.log r := by simp [w, add_re, mul_re]
  have hwI : w.im = θ := by simp [w, add_im, mul_im]
  have hLow : α ≤ w.im := by rw [hwI]; exact hθ.1
  have hHigh : w.im ≤ β := by rw [hwI]; exact hθ.2
  have h := PhragmenLindelof.horizontal_strip hG.diffContOnCl
    ⟨3, hExponent, 8 * B, hGrowthG⟩ hb ht hLow hHigh
  change ‖F (exp w)‖ ≤ C at h
  rwa [hRay w, hwR, hwI, Real.exp_log hr'] at h

end WP.Analysis.PainleveCauchyActual
