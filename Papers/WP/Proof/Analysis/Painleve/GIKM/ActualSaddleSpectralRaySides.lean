import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleSpectralSeparation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevDeformedSpectralSectors

/-! Actual saddle sides of the spectral rays away from both limiting directions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set PainleveSpectralConeActual
open scoped Topology

private theorem spectralRay_parts (r θ : ℝ) :
    (spectralConeRay r θ).re = r * Real.cos θ ∧
    (spectralConeRay r θ).im = r * Real.sin θ := by
  constructor
  · simp [spectralConeRay, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  · simp [spectralConeRay, Complex.exp_im, Complex.mul_re, Complex.mul_im]

/-- The original ray uses the principal spectral angle in its full branch range. -/
theorem arg_spectralRay {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi) : (spectralConeRay r θ).arg = θ := by
  rw [spectralConeRay, arg_real_mul _ hr, mul_comm I, arg_exp_mul_I]
  rw [toIocMod_eq_self]
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  exact hθ

private theorem spectralRay_neg_eq_conj (r θ : ℝ) :
    spectralConeRay r (-θ) = starRingEnd ℂ (spectralConeRay r θ) := by
  rw [spectralConeRay, spectralConeRay, map_mul, conj_ofReal, ← Complex.exp_conj, map_mul,
    conj_I, conj_ofReal, ofReal_neg, neg_mul, mul_neg]

private theorem re_lt_of_arg_gt_of_matching_pos_height {z w : ℂ}
    (hI : 0 < z.im) (hSame : w.im = z.im) (hArg : z.arg < w.arg) : w.re < z.re := by
  have hz : z ≠ 0 := fun h => hI.ne' (h ▸ zero_im)
  have hw : w ≠ 0 := fun h => hI.ne' (hSame ▸ (h ▸ zero_im))
  have hA : 0 ≤ z.arg := arg_nonneg_iff.mpr hI.le
  have hs : 0 < Real.sin (w.arg - z.arg) := Real.sin_pos_of_pos_of_lt_pi
    (sub_pos.mpr hArg) (by
      have hPos : 0 < z.arg := lt_of_le_of_ne hA fun he =>
        hI.ne' (arg_eq_zero_iff.mp he.symm).2
      linarith [arg_le_pi w])
  rw [Real.sin_sub, sin_arg, sin_arg, cos_arg hz, cos_arg hw,
    div_mul_div_comm, div_mul_div_comm] at hs
  have hl : 0 < ‖w‖ * ‖z‖ := mul_pos (norm_pos_iff.mpr hw) (norm_pos_iff.mpr hz)
  rw [← sub_div, div_pos_iff_of_pos_right hl, hSame, mul_comm w.re z.im, ← mul_sub] at hs
  exact sub_pos.mp (pos_of_mul_pos_right hs hI.le)

private theorem eventually_saddle_end_arg_at_ray_height {a θ : ℝ} {η : ℝ → Prop}
    (ha : 0 < a) (hθ : θ ∈ Ioo 0 Real.pi)
    (hNear : ∀ᶠ q : ℝ in atBot, η (saddleContour a q).arg) :
    ∀ᶠ r : ℝ in atTop, ∀ q : ℝ, (saddleContour a q).im = (spectralConeRay r θ).im →
      η (saddleContour a q).arg := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  obtain ⟨q₀, hq₀⟩ := eventually_atBot.mp hNear
  filter_upwards [eventually_gt_atTop ((saddleContour a q₀).im / Real.sin θ)] with r hr
  intro q hq
  apply hq₀
  by_contra! hBad
  have hLess := saddleContour_im_strictAnti ha hBad
  change (saddleContour a q).im < (saddleContour a q₀).im at hLess
  rw [hq, (spectralRay_parts r θ).2] at hLess
  exact hLess.not_gt ((div_lt_iff₀ hs).mp hr)

/-- Positive-angle rays before the upper saddle direction eventually lie on the plus side. -/
theorem eventually_spectralRay_mem_saddlePlusSide_of_upper {a θ : ℝ}
    (ha : 0 < a) (hθ : 0 < θ) (hS : θ < 2 * Real.pi / 5) :
    ∀ᶠ r : ℝ in atTop, spectralConeRay r θ ∈ saddlePlusSide a := by
  have hθi : θ ∈ Ioo 0 Real.pi := ⟨hθ, by linarith [Real.pi_pos]⟩
  have hθ' : θ ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], hθi.2.le⟩
  have hArg := (saddleContour_arg_atBot ha).eventually_const_lt hS
  filter_upwards [eventually_saddle_end_arg_at_ray_height (η := fun x => θ < x) ha hθi hArg,
    eventually_gt_atTop (0 : ℝ)] with r hr hr'
  intro q hq
  have hI : 0 < (spectralConeRay r θ).im := by
    rw [(spectralRay_parts r θ).2]
    exact mul_pos hr' (Real.sin_pos_of_mem_Ioo hθi)
  apply re_lt_of_arg_gt_of_matching_pos_height hI hq
  rw [arg_spectralRay hr' hθ']
  exact hr q hq

/-- Positive-angle rays after the upper saddle direction eventually lie on the minus side. -/
theorem eventually_spectralRay_mem_saddleMinusSide_of_upper {a θ : ℝ}
    (ha : 0 < a) (hθ : θ < Real.pi) (hS : 2 * Real.pi / 5 < θ) :
    ∀ᶠ r : ℝ in atTop, spectralConeRay r θ ∈ saddleMinusSide a := by
  have hθi : θ ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], hθ⟩
  have hθ' : θ ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith [hθi.1, Real.pi_pos], hθ.le⟩
  have hArg := (saddleContour_arg_atBot ha).eventually_lt_const hS
  filter_upwards [eventually_saddle_end_arg_at_ray_height (η := fun x => x < θ) ha hθi hArg,
    eventually_gt_atTop (0 : ℝ)] with r hr hr'
  intro q hq
  have hI : 0 < (saddleContour a q).im := by
    rw [hq, (spectralRay_parts r θ).2]
    exact mul_pos hr' (Real.sin_pos_of_mem_Ioo hθi)
  apply re_lt_of_arg_gt_of_matching_pos_height hI hq.symm
  rw [arg_spectralRay hr' hθ']
  exact hr q hq

/-- Reflection of the actual saddle preserves the plus-side condition. -/
theorem spectralRay_neg_mem_saddlePlusSide_iff {a r θ : ℝ} :
    spectralConeRay r (-θ) ∈ saddlePlusSide a ↔ spectralConeRay r θ ∈ saddlePlusSide a := by
  have hF (φ : ℝ) (h : spectralConeRay r φ ∈ saddlePlusSide a) :
      spectralConeRay r (-φ) ∈ saddlePlusSide a := by
    intro q hq
    rw [spectralRay_neg_eq_conj] at hq ⊢
    have h' : (saddleContour a (-q)).im = (spectralConeRay r φ).im := by
      rw [saddleContour_conj, conj_im, hq, conj_im, neg_neg]
    simpa only [saddleContour_conj, conj_re] using h (-q) h'
  exact ⟨fun h => neg_neg θ ▸ hF (-θ) h, hF θ⟩

/-- Reflection of the actual saddle preserves the minus-side condition. -/
theorem spectralRay_neg_mem_saddleMinusSide_iff {a r θ : ℝ} :
    spectralConeRay r (-θ) ∈ saddleMinusSide a ↔ spectralConeRay r θ ∈ saddleMinusSide a := by
  have hF (φ : ℝ) (h : spectralConeRay r φ ∈ saddleMinusSide a) :
      spectralConeRay r (-φ) ∈ saddleMinusSide a := by
    intro q hq
    rw [spectralRay_neg_eq_conj] at hq ⊢
    have h' : (saddleContour a (-q)).im = (spectralConeRay r φ).im := by
      rw [saddleContour_conj, conj_im, hq, conj_im, neg_neg]
    simpa only [saddleContour_conj, conj_re] using h (-q) h'
  exact ⟨fun h => neg_neg θ ▸ hF (-θ) h, hF θ⟩

end WP.Analysis.PainleveKapaevSaddleActual
