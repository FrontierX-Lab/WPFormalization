import Papers.WP.Proof.Analysis.Painleve.CCH.ActualComplementaryCycleIdentification

/-! Normalization of the same original quotient at the other degenerate fiber.
All limiting statements use the actual upper parameter domain. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveSchwarzMiddle
open Complex Set Filter Metric MeasureTheory
open PainleveNativeElliptic PainleveCardano PainleveNote9FullDomain PainleveActualHat
open PainleveNativeLowerContour PainleveNativeContourVariation PainleveOriginalContour
open PainleveNativeExpandedLower PainleveNativeNote9Graph PainleveOriginalSchwarz
open scoped Topology

theorem originalSchwarz_static_reflection {s : ℂ} (hs : s ∈ reflectionLens) :
    originalSchwarzMap s = 1 - star (originalSchwarzMap (periodReflection s)) := by
  have hH := originalHat_static_reflection hs
  have hJ := originalJ_static_reflection hs
  have hn := originalJ_ne_zero hs.2
  have he : actualHatPeriod s = positiveNote9Period s -
      I * star (actualHatPeriod (periodReflection s)) := by linear_combination hH
  unfold originalSchwarzMap
  rw [he, hJ, star_div₀]
  have hn' : star (positiveNote9Period (periodReflection s)) ≠ 0 := by simpa using hn
  field_simp [hn', I_ne_zero]

lemma originalJ_upper_zero_limit :
    Tendsto positiveNote9Period (𝓝[{s : ℂ | 0 < s.im}] (0 : ℂ)) (𝓝 (-24 / 5 : ℂ)) := by
  have hc := (originalJ_continuousOn_closed 0
    (by norm_num [originalClosedDomain])).tendsto
  have hi : Tendsto (id : ℂ → ℂ) (𝓝[{s : ℂ | 0 < s.im}] (0 : ℂ))
      (𝓝[originalClosedDomain] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1))] with s hs hb
    refine ⟨hs.le, ?_⟩
    have hh : ‖s‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hb
    exact hh.le.trans (by norm_num)
  simpa only [Function.comp_id, originalJ_zero] using hc.comp hi

/-- The full upper germ is the actual contour normalization, not only a real trace. -/
theorem originalSchwarz_zero_normalized_upper :
    Tendsto (fun s : ℂ => originalSchwarzMap s / s)
      (𝓝[{s : ℂ | 0 < s.im}] (0 : ℂ)) (𝓝 (-5 * (Real.pi : ℂ) * I / 24)) := by
  have hh := actualHatPeriod_div_parameter_limit.div originalJ_upper_zero_limit
    (by norm_num : (-24 / 5 : ℂ) ≠ 0)
  convert hh using 1
  · funext s
    change actualHatPeriod s / positiveNote9Period s / s =
      (actualHatPeriod s / s) / positiveNote9Period s
    ring
  · ring

lemma periodReflection_minus_limit :
    Tendsto periodReflection (𝓝[{s : ℂ | 0 < s.im}] (-4 / 3 : ℂ))
      (𝓝[{s : ℂ | 0 < s.im}] (0 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous periodReflection := by unfold periodReflection; fun_prop
    simpa [periodReflection] using (hc.continuousAt (x := (-4 / 3 : ℂ))).tendsto.mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rwa [periodReflection_im]

lemma reflectionLens_eventually_minus :
    ∀ᶠ s : ℂ in 𝓝[{s : ℂ | 0 < s.im}] (-4 / 3 : ℂ), s ∈ reflectionLens := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (Metric.ball_mem_nhds (-4 / 3 : ℂ) (by norm_num : (0 : ℝ) < 1))] with s hs hb
  have hh : ‖s - (-4 / 3 : ℂ)‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hb
  have hΦ : ‖periodReflection s‖ = ‖s - (-4 / 3 : ℂ)‖ := by
    rw [show periodReflection s = -star (s - (-4 / 3 : ℂ)) by
      simp [periodReflection], norm_neg, norm_star]
  have hc : ‖(-4 / 3 : ℂ)‖ = 4 / 3 := by norm_num
  refine ⟨⟨hs, ?_⟩, ?_⟩
  · have hn := norm_le_norm_sub_add s (-4 / 3 : ℂ)
    rw [hc] at hn
    linarith
  · exact ⟨by rwa [periodReflection_im], by rw [hΦ]; linarith⟩

/-- The reflected slope includes its actual + sign and its literal factor 5π/24. -/
theorem originalSchwarz_minus_normalized_upper :
    Tendsto (fun s : ℂ => (originalSchwarzMap s - 1) / (s + 4 / 3))
      (𝓝[{s : ℂ | 0 < s.im}] (-4 / 3 : ℂ)) (𝓝 (5 * (Real.pi : ℂ) * I / 24)) := by
  have hh := originalSchwarz_zero_normalized_upper.comp periodReflection_minus_limit
  have hc := (continuous_star : Continuous (star : ℂ → ℂ)).continuousAt.tendsto.comp hh
  have hn : star (-5 * (Real.pi : ℂ) * I / 24) = 5 * (Real.pi : ℂ) * I / 24 := by
    simp
  rw [hn] at hc
  apply hc.congr'
  filter_upwards [reflectionLens_eventually_minus] with s hs
  rw [originalSchwarz_static_reflection hs]
  simp only [Function.comp_def, star_div₀, periodReflection]
  simp only [star_sub, star_neg, star_div₀, star_ofNat, star_star]
  rw [show (-4 / 3 : ℂ) - s = -(s + 4 / 3) by ring, div_neg]
  ring

/-- The endpoint value is a genuine full upper-domain limit of the same quotient. -/
theorem originalSchwarz_minus_upper_limit :
    Tendsto originalSchwarzMap (𝓝[{s : ℂ | 0 < s.im}] (-4 / 3 : ℂ)) (𝓝 (1 : ℂ)) := by
  have hg : Tendsto (fun s : ℂ => s + 4 / 3)
      (𝓝[{s : ℂ | 0 < s.im}] (-4 / 3 : ℂ)) (𝓝 (0 : ℂ)) := by
    convert ((continuousAt_id (x := (-4 / 3 : ℂ))).add_const
      (4 / 3 : ℂ)).tendsto.mono_left nhdsWithin_le_nhds using 1 <;> norm_num
  have hh := originalSchwarz_minus_normalized_upper.mul hg
  have hc : Tendsto (fun s : ℂ => 1 +
      (originalSchwarzMap s - 1) / (s + 4 / 3) * (s + 4 / 3))
      (𝓝[{s : ℂ | 0 < s.im}] (-4 / 3 : ℂ)) (𝓝 (1 : ℂ)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add hh
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn : s + 4 / 3 ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    norm_num at hi
    linarith
  rw [div_mul_cancel₀ _ hn]
  ring

end WP.Analysis.PainleveSchwarzMiddle
