import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedContourReconstruction

/-! Quantitative separation from all five original supports on the reference spectral ray. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Metric Set PainleveKapaevActual PainleveSpectralConeActual
open scoped Topology

private theorem re_im_reference_direction {r : ℝ} :
    (spectralConeRay r (Real.pi / 5)).re = r * Real.cos (Real.pi / 5) ∧
    (spectralConeRay r (Real.pi / 5)).im = r * Real.sin (Real.pi / 5) := by
  constructor
  · simp [spectralConeRay, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  · simp [spectralConeRay, Complex.exp_im, Complex.mul_re, Complex.mul_im]

private theorem re_le_scale_of_mem_exterior {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {w : ℂ} {upper : Bool} (hw : w ∈ actualDividedExteriorSupport a ρ upper) :
    w.re ≤ a := by
  rw [actualDividedExteriorSupport_eq_image] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  change (actualExteriorHolomorphicChart a upper (t : ℂ)).re ≤ a
  rw [actualExteriorHolomorphicChart_real]
  have ht₀ := (half_pos (mul_pos h.positiveScale h.positiveRadius)).trans_le ht
  cases upper <;> simp [kapaevPhysicalUpperRay, kapaevPhysicalLowerRay] <;>
    linarith [h.positiveScale]

private theorem re_le_scale_of_mem_circle {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {w : ℂ} (hw : w ∈ sphere (-2 * (a : ℂ)) (a * ρ)) : w.re ≤ a := by
  have hρ := mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
  have hNorm := re_le_norm (w - (-2 * (a : ℂ)))
  rw [mem_sphere, dist_eq_norm] at hw
  rw [hw] at hNorm
  norm_num [sub_re, mul_re] at hNorm
  linarith [h.positiveScale]

/-- Each actual component stays a positive fraction of the outer spectral
radius away from the original reference ray. -/
theorem exists_actualDividedReference_separation {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ r : ℝ in atTop, ∀ k : Fin 5,
      ∀ w ∈ actualDividedComponentSupport a ρ k,
        d * r ≤ ‖w - spectralConeRay r (Real.pi / 5)‖ := by
  let θ := Real.pi / 5
  let s := Real.sin θ
  let c := Real.cos θ - s / 2
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hθ' : θ < Real.pi / 4 := by dsimp only [θ]; linarith [Real.pi_pos]
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.pi_pos])
  have hsc : s ≤ Real.cos θ := by
    dsimp only [s]
    rw [← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ.le (by linarith [Real.pi_pos])
      (by linarith [hθ'])
  have hc : 0 < c := by dsimp only [c]; linarith
  let d := min s (c / 3)
  refine ⟨d, lt_min hs (by positivity), ?_⟩
  have hD₁ : d ≤ s := min_le_left _ _
  have hD₂ : d ≤ c / 3 := min_le_right _ _
  filter_upwards [eventually_ge_atTop (2 * a / c), eventually_ge_atTop (0 : ℝ)] with r hr hr₀
  let z := spectralConeRay r θ
  have hR : 2 * a ≤ r * c := (div_le_iff₀ hc).mp hr
  obtain ⟨hre, him⟩ := re_im_reference_direction (r := r)
  have hRe : z.re = r * Real.cos θ := hre
  have hIm : z.im = r * s := him
  have hBasic₁ := mul_le_mul_of_nonneg_right hD₁ hr₀
  have hBasic₂ := mul_le_mul_of_nonneg_right hD₂ hr₀
  have hLowIm {w : ℂ} (hw : w.im ≤ 0) : d * r ≤ ‖w - z‖ := by
    have hb := im_le_norm (z - w)
    rw [sub_im, hIm, norm_sub_rev z w] at hb
    nlinarith only [hb, hw, hBasic₁]
  have hLowRe {w : ℂ} (hw : w.re ≤ a) : d * r ≤ ‖w - z‖ := by
    have hb := re_le_norm (z - w)
    rw [sub_re, hRe, norm_sub_rev z w] at hb
    have hrs : 0 ≤ r * s := mul_nonneg hr₀ hs.le
    dsimp only [c] at hR hBasic₂
    nlinarith only [hb, hw, hBasic₂, hR, hrs, h.positiveScale]
  intro k w hw
  fin_cases k
  · change w ∈ range (saddleContour a) at hw
    obtain ⟨q, rfl⟩ := hw
    by_cases hi : (saddleContour a q).im ≤ 0
    · exact hLowIm hi
    · have hg := saddleContour_re_le_height h.positiveScale q
      rw [abs_of_pos (lt_of_not_ge hi)] at hg
      have hb := re_le_norm (z - saddleContour a q)
      have hb' := im_le_norm (saddleContour a q - z)
      rw [sub_re, hRe, norm_sub_rev z (saddleContour a q)] at hb
      rw [sub_im, hIm] at hb'
      dsimp only [c] at hR hBasic₂
      nlinarith only [hg, hb, hb', hR, hBasic₂]
  · change w ∈ actualDividedPositiveSegmentSupport a ρ at hw
    obtain ⟨t, _, rfl⟩ := hw
    exact hLowIm (by rw [ofReal_im])
  · exact hLowRe (re_le_scale_of_mem_circle h hw)
  · exact hLowRe (re_le_scale_of_mem_exterior h (upper := true) hw)
  · exact hLowRe (re_le_scale_of_mem_exterior h (upper := false) hw)

/-- The original outer reference ray eventually avoids the supporting lines
as well as the physical saddle and circle. -/
theorem eventually_actualDividedReferenceRay_off_support {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) : ∀ᶠ r : ℝ in atTop,
    spectralConeRay r (Real.pi / 5) ∈ actualDividedOffSupport a ρ := by
  let θ := Real.pi / 5
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hθ' : θ < Real.pi / 4 := by dsimp only [θ]; linarith [Real.pi_pos]
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.pi_pos])
  have hSC : Real.sin θ ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ.le (by linarith [Real.pi_pos])
      (by linarith [hθ'])
  have hThree : 1 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨d, hd, hSep⟩ := exists_actualDividedReference_separation h
  filter_upwards [hSep, eventually_gt_atTop (0 : ℝ)] with r hr hr₀
  let z := spectralConeRay r θ
  have hzR : z.re = r * Real.cos θ := re_im_reference_direction.1
  have hzI : z.im = r * Real.sin θ := re_im_reference_direction.2
  have hR : 0 < z.re := hzR ▸ mul_pos hr₀ hc
  have hI : 0 < z.im := hzI ▸ mul_pos hr₀ hs
  have hLe : z.im ≤ z.re := by rw [hzI, hzR]; exact mul_le_mul_of_nonneg_left hSC hr₀.le
  have hBoth : z.im < Real.sqrt 3 * (z.re + 2 * a) := by
    have hP : 0 ≤ z.re + 2 * a := by linarith [h.positiveScale]
    have hP' := mul_le_mul_of_nonneg_right hThree hP
    linarith [h.positiveScale]
  change z ∈ actualDividedOffSupport a ρ
  rintro ((((hSad | hReal) | hUp) | hLow) | hCircle)
  · have hd' := hr 0 z hSad
    rw [sub_self, norm_zero] at hd'
    exact (mul_pos hd hr₀).not_ge hd'
  · exact hI.ne' hReal
  · change Real.sqrt 3 * (z.re + 2 * a) + z.im = 0 at hUp
    linarith
  · change Real.sqrt 3 * (z.re + 2 * a) - z.im = 0 at hLow
    linarith
  · have hd' := hr 2 z hCircle
    rw [sub_self, norm_zero] at hd'
    exact (mul_pos hd hr₀).not_ge hd'

end WP.Analysis.PainleveKapaevSaddleActual
