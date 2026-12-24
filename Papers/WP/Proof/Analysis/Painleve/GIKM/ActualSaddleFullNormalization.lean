import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleHorizontalUniformBounds

/-! Full off-curve infinity normalization of the SAME actual Cauchy matrix model. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveKapaevSaddleActual
open Complex Set Filter Metric MeasureTheory Bornology
open PainleveSpectralActual PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

def saddleFullInfinity (a : ℝ) : Filter ℂ := cocompact ℂ ⊓ 𝓟 (saddleOffContour a)

def saddleBoundedHeightSet (a Q : ℝ) : Set ℂ :=
  {z | z ∈ saddleOffContour a ∧ ∃ p : ℝ, |p| ≤ Q ∧ (saddleContour a p).im = z.im}

lemma saddleKernel_fixed_tendsto (a q : ℝ) :
    Tendsto (fun z : ℂ => saddleKernel a z q) (cocompact ℂ) (𝓝 0) := by
  have hd : Tendsto (fun z : ℂ => ‖saddleContour a q - z‖) (cocompact ℂ) atTop := by
    simpa only [dist_eq_norm, norm_sub_rev] using
      tendsto_dist_right_cocompact_atTop (saddleContour a q)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hi := (tendsto_inv_atTop_zero.comp hd).const_mul ‖actualSaddleIntegrand a q‖
  simpa only [saddleKernel, norm_div, div_eq_mul_inv, norm_mul, norm_inv, mul_zero,
    Function.comp_def] using hi

lemma saddleBoundedHeight_denominator {a Q : ℝ} (ha : 0 < a) (_hQ : 2 ≤ Q) {z : ℂ}
    (hz : 30 * a * (Q + 2) ^ 2 + a + 1 ≤ ‖z‖) {p : ℝ} (hp : |p| ≤ Q)
    (hheight : (saddleContour a p).im = z.im) (q : ℝ) :
    min 1 (6 * a) ≤ ‖saddleContour a q - z‖ := by
  by_cases hq : |q| ≤ Q + 1
  · have hΓ : ‖saddleContour a q‖ ≤ 30 * a * (Q + 2) ^ 2 + a := by
      have ht := norm_add_le (saddleContour a q - a) (a : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at ht
      have hpow : (1 + |q|) ^ 2 ≤ (Q + 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hb := saddleContour_from_saddle_bound ha q
      have hm := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 30 * a)
      linarith
    have ht := norm_sub_norm_le z (saddleContour a q)
    rw [norm_sub_rev] at ht
    exact (min_le_left (1 : ℝ) (6 * a)).trans (by linarith)
  · have hqp : 1 ≤ |q - p| := by
      have ht := abs_sub_le q p 0
      simp only [sub_zero] at ht
      linarith
    have hd := saddleHorizontal_denominator ha hheight q
    exact (min_le_right (1 : ℝ) (6 * a)).trans (by nlinarith)

/-- On bounded-height lines one true integrable majorant controls all sufficiently large z. -/
theorem actualSaddleCauchy_bounded_height_tendsto {a Q : ℝ} (ha : 0 < a) (hQ : 2 ≤ Q) :
    Tendsto (actualSaddleCauchy a) (cocompact ℂ ⊓ 𝓟 (saddleBoundedHeightSet a Q)) (𝓝 0) := by
  have : (cocompact ℂ).IsCountablyGenerated := by
    rw [← cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  let d := min 1 (6 * a)
  have hd : 0 < d := by dsimp [d]; positivity
  have hn : Tendsto (fun z : ℂ => ‖z‖)
      (cocompact ℂ ⊓ 𝓟 (saddleBoundedHeightSet a Q)) atTop :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
  have hmem : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 (saddleBoundedHeightSet a Q),
      z ∈ saddleBoundedHeightSet a Q :=
    (show ∀ᶠ z in 𝓟 (saddleBoundedHeightSet a Q), z ∈ saddleBoundedHeightSet a Q by simp)
      |>.filter_mono inf_le_right
  have hh := tendsto_integral_filter_of_dominated_convergence
    (fun q => ‖actualSaddleIntegrand a q‖ / d)
    (Eventually.of_forall (saddleKernel_measurable ha))
    (show ∀ᶠ z in cocompact ℂ ⊓ 𝓟 (saddleBoundedHeightSet a Q),
      ∀ᵐ q : ℝ, ‖saddleKernel a z q‖ ≤ ‖actualSaddleIntegrand a q‖ / d from by
      filter_upwards [hmem, hn.eventually_ge_atTop (30 * a * (Q + 2) ^ 2 + a + 1)] with z hz hzN
      obtain ⟨p, hp, hheight⟩ := hz.2
      exact ae_of_all _ (fun q => by
        rw [saddleKernel, norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hd
          (saddleBoundedHeight_denominator ha hQ hzN hp hheight q)))
    ((actualSaddleIntegrand_integrable ha).norm.div_const d)
    (ae_of_all _ (fun q => (saddleKernel_fixed_tendsto a q).mono_left inf_le_left))
  convert! hh using 1
  simp only [integral_zero]

/-- The complete off-curve cocompact limit; no distance-cone restriction remains. -/
theorem actualSaddleCauchy_full_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (actualSaddleCauchy a) (saddleFullInfinity a) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨Q, hQ, hfar⟩ := actualSaddleCauchy_far_height ha hε
  have hbounded := (Metric.tendsto_nhds.mp (actualSaddleCauchy_bounded_height_tendsto ha hQ)) ε hε
  simp only [dist_zero_right] at hbounded
  rw [eventually_inf_principal] at hbounded
  have hmem : ∀ᶠ z in saddleFullInfinity a, z ∈ saddleOffContour a :=
    (show ∀ᶠ z in 𝓟 (saddleOffContour a), z ∈ saddleOffContour a by simp)
      |>.filter_mono inf_le_right
  filter_upwards [hbounded.filter_mono inf_le_left, hmem] with z hzB hz
  rw [dist_zero_right]
  obtain ⟨p, hp⟩ := saddleContour_height_surjective ha z.im
  by_cases hqp : Q ≤ |p|
  · exact hfar p hqp z hz hp
  · exact hzB ⟨hz, p, (le_of_not_ge hqp), hp⟩

/-- The negative real axis genuinely enters the FULL normalization filter. -/
theorem negativeReal_tendsto_saddleFullInfinity {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ => -(r : ℂ)) atTop (saddleFullInfinity a) := by
  apply tendsto_inf.mpr
  constructor
  · rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have hh : (fun r : ℝ => ‖-(r : ℂ)‖) =ᶠ[atTop] id := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, id_eq]
    exact tendsto_congr' hh |>.mpr tendsto_id
  · apply tendsto_principal.mpr
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rintro ⟨q, hq⟩
    have he := congrArg Complex.re hq
    simp only [neg_re, ofReal_re] at he
    linarith [saddleContour_re_lower ha q]

theorem saddleFullInfinity_neBot {a : ℝ} (ha : 0 < a) : NeBot (saddleFullInfinity a) :=
  (negativeReal_tendsto_saddleFullInfinity ha).neBot

theorem actualSaddleModel_full_tendsto {a : ℝ} (ha : 0 < a) (s : ℂ) :
    Tendsto (actualSaddleModel a s) (saddleFullInfinity a) (𝓝 1) := by
  have hh := ((actualSaddleCauchy_full_tendsto ha).const_mul
    (s / ((4 : ℂ) * (Real.pi : ℂ) * I))).smul_const (saddleModelMatrix a)
  convert! tendsto_const_nhds.add hh using 1
  simp only [mul_zero, zero_smul, add_zero]

/-- The original explicit nilpotent inverse has the SAME complete normalization. -/
theorem actualSaddleModel_inverse_full_tendsto {a : ℝ} (ha : 0 < a) (s : ℂ) :
    Tendsto (fun z : ℂ => (1 : Mat2) -
      (s / ((4 : ℂ) * (Real.pi : ℂ) * I) * actualSaddleCauchy a z) • saddleModelMatrix a)
      (saddleFullInfinity a) (𝓝 1) := by
  have hh := ((actualSaddleCauchy_full_tendsto ha).const_mul
    (s / ((4 : ℂ) * (Real.pi : ℂ) * I))).smul_const (saddleModelMatrix a)
  simpa only [mul_zero, zero_smul, sub_zero] using tendsto_const_nhds.sub hh

end WP.Analysis.PainleveKapaevSaddleActual
