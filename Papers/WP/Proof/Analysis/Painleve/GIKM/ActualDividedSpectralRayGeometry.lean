import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedReferenceSeparation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleSpectralRaySides

/-! Proportional separation of spectral rays from the original five contour supports. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Metric Set PainleveSpectralConeActual
open scoped Topology

private theorem spectralRay_parts' (r θ : ℝ) :
    (spectralConeRay r θ).re = r * Real.cos θ ∧
    (spectralConeRay r θ).im = r * Real.sin θ := by
  constructor
  · simp [spectralConeRay, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  · simp [spectralConeRay, Complex.exp_im, Complex.mul_re, Complex.mul_im]

private theorem exists_affine_line_spectralRay_distance {u v b θ : ℝ}
    (hNonparallel : u * Real.cos θ + v * Real.sin θ ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ r : ℝ in atTop,
      ∀ w : ℂ, u * w.re + v * w.im + b = 0 → d * r ≤ ‖w - spectralConeRay r θ‖ := by
  let s := u * Real.cos θ + v * Real.sin θ
  let m := |u| + |v| + 1
  let d := |s| / (2 * m)
  have hm : 0 < m := by dsimp [m]; positivity
  have hs : 0 < |s| := abs_pos.mpr hNonparallel
  refine ⟨d, div_pos hs (by positivity), ?_⟩
  filter_upwards [eventually_ge_atTop (2 * |b| / |s|),
    eventually_ge_atTop (0 : ℝ)] with r hr hr₀
  intro w hw
  let z := spectralConeRay r θ
  have hR : 2 * |b| ≤ r * |s| := (div_le_iff₀ hs).mp hr
  have hZ : u * z.re + v * z.im = r * s := by
    change u * (spectralConeRay r θ).re + v * (spectralConeRay r θ).im = _
    rw [(spectralRay_parts' r θ).1, (spectralRay_parts' r θ).2]
    dsimp only [s]
    ring
  have hA : u * (z - w).re + v * (z - w).im = r * s + b := by
    rw [sub_re, sub_im]
    linarith only [hw, hZ]
  have hB := abs_add_le (u * (z - w).re + v * (z - w).im) (-b)
  rw [hA, add_neg_cancel_right, abs_neg, abs_mul, abs_of_nonneg hr₀] at hB
  have hF := abs_add_le (u * (z - w).re) (v * (z - w).im)
  rw [hA, abs_mul, abs_mul] at hF
  have hC₁ := mul_le_mul_of_nonneg_left (abs_re_le_norm (z - w)) (abs_nonneg u)
  have hC₂ := mul_le_mul_of_nonneg_left (abs_im_le_norm (z - w)) (abs_nonneg v)
  have hAll : r * |s| ≤ 2 * m * ‖z - w‖ := by
    dsimp only [m]
    nlinarith only [hR, hB, hF, hC₁, hC₂, norm_nonneg (z - w)]
  rw [norm_sub_rev z w] at hAll
  change |s| / (2 * m) * r ≤ _
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity : 0 < 2 * m)).mpr (by nlinarith only [hAll])

private theorem exists_circle_support_spectralRay_distance {a ρ θ : ℝ}
    (h : KapaevMixedContourScale a ρ) : ∀ᶠ r : ℝ in atTop,
      ∀ w ∈ sphere (-2 * (a : ℂ)) (a * ρ),
        1 / 2 * r ≤ ‖w - spectralConeRay r θ‖ := by
  let B := a * ρ + 2 * a
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact add_nonneg (mul_nonneg h.positiveScale.le h.positiveRadius.le)
      (by linarith [h.positiveScale])
  filter_upwards [eventually_ge_atTop (2 * B)] with r hr
  intro w hw
  have hr₀ : 0 ≤ r := (by positivity : 0 ≤ 2 * B).trans hr
  have he : ‖w + 2 * (a : ℂ)‖ = a * ρ := by
    rw [mem_sphere, dist_eq_norm,
      show w - (-2 * (a : ℂ)) = w + 2 * (a : ℂ) by ring] at hw
    exact hw
  have hW := norm_sub_le (w + 2 * (a : ℂ)) (2 * (a : ℂ))
  rw [add_sub_cancel_right, he, norm_mul, Complex.norm_ofNat, norm_real, Real.norm_eq_abs,
    abs_of_pos h.positiveScale] at hW
  have hD := norm_sub_norm_le (spectralConeRay r θ) w
  rw [spectralConeRay_norm hr₀, norm_sub_rev] at hD
  dsimp only [B] at hr
  linarith only [hr, hW, hD]

private theorem support_affine_line {a ρ : ℝ} {upper : Bool} {w : ℂ}
    (hw : w ∈ actualDividedExteriorSupport a ρ upper) :
    Real.sqrt 3 * (w.re + 2 * a) + (if upper then 1 else -1 : ℝ) * w.im = 0 := by
  rw [actualDividedExteriorSupport_eq_image] at hw
  obtain ⟨t, _, rfl⟩ := hw
  change Real.sqrt 3 * ((actualExteriorHolomorphicChart a upper (t : ℂ)).re + 2 * a) +
      (if upper then 1 else -1 : ℝ) * (actualExteriorHolomorphicChart a upper (t : ℂ)).im = 0
  rw [actualExteriorHolomorphicChart_real]
  cases upper <;> simp [kapaevPhysicalUpperRay, kapaevPhysicalLowerRay] <;> ring

/-- A spectral ray distinct from the supporting line directions and the two
limiting saddle directions stays proportionally separated from every component
and eventually belongs to the original common off-contour set. -/
theorem exists_actualDividedSpectralRay_geometry {a ρ θ : ℝ}
    (h : KapaevMixedContourScale a ρ)
    (hSin : Real.sin θ ≠ 0)
    (hUp : Real.sqrt 3 * Real.cos θ + Real.sin θ ≠ 0)
    (hLow : Real.sqrt 3 * Real.cos θ - Real.sin θ ≠ 0)
    (hS₁ : exp (I * ((2 * Real.pi / 5 : ℝ) : ℂ)) ≠ exp (I * (θ : ℂ)))
    (hS₂ : exp (I * ((-2 * Real.pi / 5 : ℝ) : ℂ)) ≠ exp (I * (θ : ℂ))) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ r : ℝ in atTop,
      spectralConeRay r θ ∈ actualDividedOffSupport a ρ ∧
        ∀ k : Fin 5, ∀ w ∈ actualDividedComponentSupport a ρ k,
          d * r ≤ ‖w - spectralConeRay r θ‖ := by
  let b := Real.sqrt 3 * (2 * a)
  obtain ⟨dS, hdS, hS⟩ := exists_saddleContour_spectralRay_distance h.positiveScale hS₁ hS₂
  obtain ⟨d₀, hd₀, h₀⟩ := exists_affine_line_spectralRay_distance
    (b := 0) (u := 0) (v := 1) (by simpa using hSin)
  obtain ⟨dU, hdU, hU⟩ := exists_affine_line_spectralRay_distance
    (b := b) (u := Real.sqrt 3) (v := 1) (by simpa using hUp)
  obtain ⟨dL, hdL, hL⟩ := exists_affine_line_spectralRay_distance
    (b := b) (u := Real.sqrt 3) (v := -1) (by simpa only [neg_one_mul, sub_eq_add_neg] using hLow)
  let d := min dS (min d₀ (min dU (min dL (1 / 2))))
  have hd : 0 < d := lt_min hdS (lt_min hd₀ (lt_min hdU (lt_min hdL (by norm_num))))
  refine ⟨d, hd, ?_⟩
  filter_upwards [hS, h₀, hU, hL, exists_circle_support_spectralRay_distance (θ := θ) h,
    eventually_gt_atTop (0 : ℝ)] with r hrS hr₀ hrU hrL hrC hr
  let z := spectralConeRay r θ
  have hR₀ (w : ℂ) (hw : w.im = 0) : d₀ * r ≤ ‖w - z‖ := by
    apply hr₀ w
    simpa using hw
  have hRU (w : ℂ) (hw : Real.sqrt 3 * (w.re + 2 * a) + w.im = 0) : dU * r ≤ ‖w - z‖ := by
    apply hrU w
    dsimp only [b]
    nlinarith only [hw]
  have hRL (w : ℂ) (hw : Real.sqrt 3 * (w.re + 2 * a) - w.im = 0) : dL * r ≤ ‖w - z‖ := by
    apply hrL w
    dsimp only [b]
    nlinarith only [hw]
  have hOff : z ∈ actualDividedOffSupport a ρ := by
    rintro ((((hSad | hReal) | hUpper) | hLower) | hCircle)
    · obtain ⟨q, hq⟩ := hSad
      have he := hrS q
      rw [hq, sub_self, norm_zero] at he
      exact (mul_pos hdS hr).not_ge he
    · have he := hR₀ z hReal
      rw [sub_self, norm_zero] at he
      exact (mul_pos hd₀ hr).not_ge he
    · have he := hRU z hUpper
      rw [sub_self, norm_zero] at he
      exact (mul_pos hdU hr).not_ge he
    · have he := hRL z hLower
      rw [sub_self, norm_zero] at he
      exact (mul_pos hdL hr).not_ge he
    · have he := hrC z hCircle
      rw [sub_self, norm_zero] at he
      exact (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hr).not_ge he
  refine ⟨hOff, ?_⟩
  intro k w hw
  fin_cases k
  · change w ∈ range (saddleContour a) at hw
    obtain ⟨q, rfl⟩ := hw
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le).trans (hrS q)
  · change w ∈ actualDividedPositiveSegmentSupport a ρ at hw
    obtain ⟨t, _, rfl⟩ := hw
    exact (mul_le_mul_of_nonneg_right (by dsimp [d]; grind) hr.le).trans
      (hR₀ _ (ofReal_im _))
  · exact (mul_le_mul_of_nonneg_right (by dsimp [d]; grind) hr.le).trans (hrC w hw)
  · exact (mul_le_mul_of_nonneg_right (by dsimp [d]; grind) hr.le).trans
      (hRU w (by simpa using support_affine_line (upper := true) hw))
  · exact (mul_le_mul_of_nonneg_right (by dsimp [d]; grind) hr.le).trans
      (hRL w (by simpa [sub_eq_add_neg] using support_affine_line (upper := false) hw))

end WP.Analysis.PainleveKapaevSaddleActual
