import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleSpectralRaySides

/-! Literal eventual sector placement for physical rays inside the original asymptotic angles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set PainleveSpectralConeActual
open scoped Topology

private theorem spectralRay_parts'' (r θ : ℝ) :
    (spectralConeRay r θ).re = r * Real.cos θ ∧
    (spectralConeRay r θ).im = r * Real.sin θ := by
  constructor
  · simp [spectralConeRay, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  · simp [spectralConeRay, Complex.exp_im, Complex.mul_re, Complex.mul_im]

theorem spectral_upper_line_slope (θ : ℝ) :
    Real.sqrt 3 * Real.cos θ + Real.sin θ = 2 * Real.cos (θ - Real.pi / 6) := by
  rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

theorem spectral_lower_line_slope (θ : ℝ) :
    Real.sqrt 3 * Real.cos θ - Real.sin θ = 2 * Real.cos (θ + Real.pi / 6) := by
  rw [Real.cos_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

private theorem upper_line_slope_pos {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 2 * Real.pi / 3) :
    0 < Real.sqrt 3 * Real.cos θ + Real.sin θ := by
  rw [spectral_upper_line_slope]
  exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)

private theorem upper_line_slope_neg {θ : ℝ} (hθ : 2 * Real.pi / 3 < θ) (hθ' : θ < Real.pi) :
    Real.sqrt 3 * Real.cos θ + Real.sin θ < 0 := by
  rw [spectral_upper_line_slope]
  exact mul_neg_of_pos_of_neg (by norm_num) (Real.cos_neg_of_pi_div_two_lt_of_lt
    (by linarith) (by linarith [Real.pi_pos]))

private theorem eventual_positive_shifted_line {a θ : ℝ} (ha : 0 < a)
    (hθ : 0 < Real.sqrt 3 * Real.cos θ + Real.sin θ) :
    ∀ᶠ r : ℝ in atTop, let z := spectralConeRay r θ
      0 < Real.sqrt 3 * (z.re + 2 * a) + z.im := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  change 0 < Real.sqrt 3 * ((spectralConeRay r θ).re + 2 * a) + (spectralConeRay r θ).im
  rw [(spectralRay_parts'' r θ).1, (spectralRay_parts'' r θ).2]
  have h := mul_pos hr hθ
  have hA := mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) ha
  nlinarith only [h, hA]

private theorem eventual_negative_shifted_line {a θ : ℝ}
    (hθ : Real.sqrt 3 * Real.cos θ + Real.sin θ < 0) :
    ∀ᶠ r : ℝ in atTop, let z := spectralConeRay r θ
      Real.sqrt 3 * (z.re + 2 * a) + z.im < 0 := by
  let c := -(Real.sqrt 3 * Real.cos θ + Real.sin θ)
  have hc : 0 < c := neg_pos.mpr hθ
  filter_upwards [eventually_gt_atTop (Real.sqrt 3 * (2 * a) / c)] with r hr
  have h := (div_lt_iff₀ hc).mp hr
  dsimp only [c] at h
  change Real.sqrt 3 * ((spectralConeRay r θ).re + 2 * a) + (spectralConeRay r θ).im < 0
  rw [(spectralRay_parts'' r θ).1, (spectralRay_parts'' r θ).2]
  nlinarith only [h]

/-- Both right-hand angular branches eventually select the original frame zero. -/
theorem eventually_actualSpectralRay_sector_zero {a θ : ℝ}
    (ha : 0 < a) (hθ : 0 < θ) (hθ' : θ < 2 * Real.pi / 5) :
    (∀ᶠ r : ℝ in atTop, spectralConeRay r θ ∈ kapaevDeformedSpectralSector a 0) ∧
      (∀ᶠ r : ℝ in atTop, spectralConeRay r (-θ) ∈ kapaevDeformedSpectralSector a 0) := by
  have h := eventually_spectralRay_mem_saddlePlusSide_of_upper ha hθ hθ'
  exact ⟨h, h.mono fun _ hr => spectralRay_neg_mem_saddlePlusSide_iff.mpr hr⟩

/-- The first outer upper and lower angular intervals select their actual frames. -/
theorem eventually_actualSpectralRay_sector_one_four {a θ : ℝ}
    (ha : 0 < a) (hθ : 2 * Real.pi / 5 < θ) (hθ' : θ < 2 * Real.pi / 3) :
    (∀ᶠ r : ℝ in atTop, spectralConeRay r θ ∈ kapaevDeformedSpectralSector a 1) ∧
      (∀ᶠ r : ℝ in atTop, spectralConeRay r (-θ) ∈ kapaevDeformedSpectralSector a 4) := by
  have hα : 0 < θ := by linarith [Real.pi_pos]
  have hβ : θ < Real.pi := by linarith [Real.pi_pos]
  have hs := Real.sin_pos_of_mem_Ioo ⟨hα, hβ⟩
  have hS := eventually_spectralRay_mem_saddleMinusSide_of_upper ha hβ hθ
  have hP := eventual_positive_shifted_line ha (upper_line_slope_pos hα hθ')
  have h : ∀ᶠ r : ℝ in atTop, r > 0 ∧ spectralConeRay r θ ∈ saddleMinusSide a ∧
      0 < Real.sqrt 3 * ((spectralConeRay r θ).re + 2 * a) + (spectralConeRay r θ).im :=
    (eventually_gt_atTop 0).and (hS.and hP)
  constructor
  · filter_upwards [h] with r ⟨hr, hR, hL⟩
    have hI : 0 < (spectralConeRay r θ).im := by
      rw [(spectralRay_parts'' r θ).2]; exact mul_pos hr hs
    exact ⟨hR, hI, hL⟩
  · filter_upwards [h] with r ⟨hr, hR, hL⟩
    have hI : (spectralConeRay r (-θ)).im < 0 := by
      rw [(spectralRay_parts'' r (-θ)).2, Real.sin_neg]
      exact mul_neg_of_pos_of_neg hr (neg_neg_of_pos hs)
    refine ⟨spectralRay_neg_mem_saddleMinusSide_iff.mpr hR, hI, ?_⟩
    change 0 < Real.sqrt 3 * ((spectralConeRay r (-θ)).re + 2 * a) - (spectralConeRay r (-θ)).im
    rw [(spectralRay_parts'' r (-θ)).1, (spectralRay_parts'' r (-θ)).2, Real.cos_neg, Real.sin_neg]
    rw [(spectralRay_parts'' r θ).1, (spectralRay_parts'' r θ).2] at hL
    linarith only [hL]

/-- The two rays adjacent to the negative real cut select the original left frames. -/
theorem eventually_actualSpectralRay_sector_two_three {a θ : ℝ}
    (ha : 0 < a) (hθ : 2 * Real.pi / 3 < θ) (hθ' : θ < Real.pi) :
    (∀ᶠ r : ℝ in atTop, spectralConeRay r θ ∈ kapaevDeformedSpectralSector a 2) ∧
      (∀ᶠ r : ℝ in atTop, spectralConeRay r (-θ) ∈ kapaevDeformedSpectralSector a 3) := by
  have hα : 0 < θ := by linarith [Real.pi_pos]
  have hs := Real.sin_pos_of_mem_Ioo ⟨hα, hθ'⟩
  have hS := eventually_spectralRay_mem_saddleMinusSide_of_upper ha hθ' (by linarith [Real.pi_pos])
  have hP := eventual_negative_shifted_line (a := a) (upper_line_slope_neg hθ hθ')
  have h : ∀ᶠ r : ℝ in atTop, r > 0 ∧ spectralConeRay r θ ∈ saddleMinusSide a ∧
      Real.sqrt 3 * ((spectralConeRay r θ).re + 2 * a) + (spectralConeRay r θ).im < 0 :=
    (eventually_gt_atTop 0).and (hS.and hP)
  constructor
  · filter_upwards [h] with r ⟨hr, hR, hL⟩
    have hI : 0 < (spectralConeRay r θ).im := by
      rw [(spectralRay_parts'' r θ).2]; exact mul_pos hr hs
    exact ⟨hR, hI, hL⟩
  · filter_upwards [h] with r ⟨hr, hR, hL⟩
    have hI : (spectralConeRay r (-θ)).im < 0 := by
      rw [(spectralRay_parts'' r (-θ)).2, Real.sin_neg]
      exact mul_neg_of_pos_of_neg hr (neg_neg_of_pos hs)
    refine ⟨spectralRay_neg_mem_saddleMinusSide_iff.mpr hR, hI, ?_⟩
    change Real.sqrt 3 * ((spectralConeRay r (-θ)).re + 2 * a) - (spectralConeRay r (-θ)).im < 0
    rw [(spectralRay_parts'' r (-θ)).1, (spectralRay_parts'' r (-θ)).2, Real.cos_neg, Real.sin_neg]
    rw [(spectralRay_parts'' r θ).1, (spectralRay_parts'' r θ).2] at hL
    linarith only [hL]

end WP.Analysis.PainleveKapaevSaddleActual
