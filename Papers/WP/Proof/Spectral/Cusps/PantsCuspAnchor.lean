import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicNeumannLimit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The exact area-one-quarter cusp anchor of (14.15). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Spectral.ShortPantsResidual

section Measure

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

private theorem integral_norm_sub_constant_sq {f : X → ℂ} (hf : MemLp f 2 μ) (c : ℂ) :
    (∫ x, ‖f x - c‖ ^ 2 ∂μ) = (∫ x, ‖f x‖ ^ 2 ∂μ) + μ.real univ * ‖c‖ ^ 2 -
      2 * (c.re * (∫ x, f x ∂μ).re + c.im * (∫ x, f x ∂μ).im) := by
  have hI : Integrable f μ := hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hI₂ := hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hr : Integrable (fun x => (f x).re) μ := Complex.reCLM.integrable_comp hI
  have hi : Integrable (fun x => (f x).im) μ := Complex.imCLM.integrable_comp hI
  let a (x : X) := c.re * (f x).re
  let b (x : X) := c.im * (f x).im
  have ha : Integrable a μ := hr.const_mul _
  have hb : Integrable b μ := hi.const_mul _
  have hc : Integrable (fun _ : X => ‖c‖ ^ 2) μ := integrable_const _
  calc
    _ = ∫ x, (‖f x‖ ^ 2 + ‖c‖ ^ 2) - 2 * (a x + b x) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, a, b]
      ring
    _ = _ := by
      have hA : Integrable (fun x => ‖f x‖ ^ 2 + ‖c‖ ^ 2) μ := hI₂.add hc
      have hB : Integrable (fun x => 2 * (a x + b x)) μ := (ha.add hb).const_mul 2
      rw [integral_sub hA hB, integral_add hI₂ hc,
        integral_const, smul_eq_mul, integral_const_mul, integral_add ha hb]
      have hRe : (∫ x, (f x).re ∂μ) = (∫ x, f x ∂μ).re := integral_re (𝕜 := ℂ) hI
      have hIm : (∫ x, (f x).im ∂μ) = (∫ x, f x ∂μ).im := integral_im (𝕜 := ℂ) hI
      simp only [a,b,integral_const_mul,hRe,hIm]

/-- An actual quarter-area zero-average restriction pins the mean of the
whole 2π-area pants. The exact variance identity keeps the factor 1+8π. -/
theorem pants_cusp_anchor_square_mass {f : X → ℂ} (hf : MemLp f 2 μ)
    (hArea : μ.real univ = 2 * Real.pi) (H : Set X)
    (hHarea : μ.real H = 1 / 4) (hZero : ∫ x in H, f x ∂μ = 0) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ (1 + 8 * Real.pi) * ∫ x, ‖f x - (⨍ y, f y ∂μ)‖ ^ 2 ∂μ := by
  let c := ⨍ x, f x ∂μ
  let V := ∫ x, ‖f x - c‖ ^ 2 ∂μ
  have hAreaH : (μ.restrict H).real univ = 1 / 4 := by
    rwa [measureReal_restrict_apply_univ]
  have hfH : MemLp f 2 (μ.restrict H) := hf.mono_measure Measure.restrict_le_self
  have hAnchor : (1 / 4) * ‖c‖ ^ 2 ≤ V := by
    have hSub := integral_norm_sub_constant_sq (μ.restrict H) hfH c
    rw [hZero,hAreaH,Complex.zero_re,Complex.zero_im,mul_zero,mul_zero,add_zero,mul_zero,sub_zero] at hSub
    have hnonneg : 0 ≤ ∫ x in H, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hF : Integrable (fun x => ‖f x - c‖ ^ 2) μ :=
      (hf.sub (memLp_const c)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    exact (le_add_of_nonneg_left hnonneg).trans (hSub.symm.le.trans
      (integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall fun _ => sq_nonneg _) hF))
  have hMean : (∫ x, f x ∂μ) = μ.real univ • c := (measure_smul_average μ f).symm
  have hVar := integral_norm_sub_constant_sq μ hf c
  rw [hMean, Complex.smul_re, Complex.smul_im, hArea, Complex.sq_norm] at hVar
  have hVar' : (∫ x, ‖f x‖ ^ 2 ∂μ) = V + (2 * Real.pi) * ‖c‖ ^ 2 := by
    change V = _ at hVar
    rw [Complex.sq_norm, Complex.normSq_apply]
    rw [Complex.normSq_apply, smul_eq_mul, smul_eq_mul] at hVar
    linarith only [hVar]
  rw [hVar']
  change V + 2 * Real.pi * ‖c‖ ^ 2 ≤ (1 + 8 * Real.pi) * V
  have h := mul_le_mul_of_nonneg_left hAnchor (show 0 ≤ 8 * Real.pi from by positivity)
  linarith only [h]

end Measure

end WP.V5.Spectral.ShortPantsResidual
