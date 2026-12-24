import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleModelBoundaryJump

/-! The original finite saddle Cauchy jump for a density analytic near the trace point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set Metric MeasureTheory
open scoped Topology NNReal

def saddleArcCauchy (a : ℝ) (F : ℂ → ℂ) (l u : ℝ) (z : ℂ) : ℂ :=
  ∫ t in l..u, F (saddleContour a t) * saddleContourDeriv a t / (saddleContour a t - z)

private def saddleArcRegularKernel (a : ℝ) (F : ℂ → ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  (F (saddleContour a t) - F z) / (saddleContour a t - z) * saddleContourDeriv a t

private lemma saddleArcRegularKernel_integrable {a : ℝ} {F : ℂ → ℂ} (hF : Continuous F)
    {z : ℂ} (hz : z ∈ saddleOffContour a) (l u : ℝ) :
    IntervalIntegrable (saddleArcRegularKernel a F z) volume l u := by
  apply ContinuousOn.intervalIntegrable
  exact (((hF.comp (saddleContour_continuous a)).sub continuous_const).continuousOn.div
    ((saddleContour_continuous a).sub continuous_const).continuousOn (fun t _ => by
      intro he
      exact hz ⟨t, sub_eq_zero.mp he⟩)).mul (saddleContourDeriv_continuous a).continuousOn

private lemma saddleArcCauchy_eq_regular_add {a : ℝ} (ha : 0 < a) {F : ℂ → ℂ} (hF : Continuous F)
    {z : ℂ} (hz : z ∈ saddleOffContour a) (l u : ℝ) :
    saddleArcCauchy a F l u z = (∫ t in l..u, saddleArcRegularKernel a F z t) + F z * saddleLocalPole a l u z := by
  have he : (fun t => F (saddleContour a t) * saddleContourDeriv a t / (saddleContour a t - z)) =
      fun t => saddleArcRegularKernel a F z t + F z * (saddleContourDeriv a t / (saddleContour a t - z)) := by
    funext t
    have hn : saddleContour a t - z ≠ 0 := fun hh => hz ⟨t, sub_eq_zero.mp hh⟩
    unfold saddleArcRegularKernel
    field_simp [hn]
    ring
  unfold saddleArcCauchy
  rw [he, intervalIntegral.integral_add (saddleArcRegularKernel_integrable hF hz l u)
    ((saddleLocalPole_integrable ha hz l u).const_mul (F z)), intervalIntegral.integral_const_mul]
  rfl

private lemma continuousAt_saddleArcRegularIntegral {a q l u : ℝ} (ha : 0 < a) {F : ℂ → ℂ}
    (hF : Continuous F) {K : ℝ≥0} {U : Set ℂ} (hU : U ∈ 𝓝 (saddleContour a q))
    (hK : LipschitzOnWith K F U) (hΓ : ∀ t ∈ uIcc l u, saddleContour a t ∈ U) :
    ContinuousAt (fun z => ∫ t in l..u, saddleArcRegularKernel a F z t) (saddleContour a q) := by
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun t => (K : ℝ) * ‖saddleContourDeriv a t‖) ?_ ?_ ?_ ?_
  · exact .of_forall fun z => ((((hF.comp (saddleContour_continuous a)).measurable.sub_const (F z)).div
      ((saddleContour_continuous a).measurable.sub_const z)).mul
      (saddleContourDeriv_continuous a).measurable).aestronglyMeasurable
  · filter_upwards [hU] with z hz
    exact ae_of_all _ (fun t ht => by
      rw [saddleArcRegularKernel, norm_mul, norm_div]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      by_cases he : saddleContour a t - z = 0
      · simp only [he, norm_zero, div_zero, NNReal.coe_nonneg]
      · exact (div_le_iff₀ (norm_pos_iff.mpr he)).mpr (hK.norm_sub_le (hΓ t (uIoc_subset_uIcc ht)) hz))
  · exact ((saddleContourDeriv_continuous a).norm.const_mul (K : ℝ)).intervalIntegrable l u
  · filter_upwards [show ∀ᵐ t : ℝ, t ≠ q from volume.ae_ne q] with t ht
    intro _
    have hn : saddleContour a t - saddleContour a q ≠ 0 :=
      sub_ne_zero.mpr (fun he => ht ((saddleContour_injective ha) he))
    exact (((continuousAt_const.sub hF.continuousAt).div
      (continuousAt_const.sub continuousAt_id) hn).mul continuousAt_const)

/-- A local analytic density has its literal oriented Cauchy jump on the physical saddle. -/
theorem saddleArcCauchy_trace_of_analyticAt {a : ℝ} (ha : 0 < a) (q : ℝ) {F : ℂ → ℂ}
    (hF : Continuous F) (hA : AnalyticAt ℂ F (saddleContour a q)) :
    ∃ r : ℝ, 0 < r ∧ ∃ L R : ℂ,
      Tendsto (saddleArcCauchy a F (q - r) (q + r)) (𝓝[saddleMinusSide a] saddleContour a q) (𝓝 L) ∧
      Tendsto (saddleArcCauchy a F (q - r) (q + r)) (𝓝[saddlePlusSide a] saddleContour a q) (𝓝 R) ∧
      R - L = 2 * Real.pi * I * F (saddleContour a q) := by
  obtain ⟨K, U, hU, hK⟩ := hA.hasStrictDerivAt.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp
    ((saddleContour_continuous a).continuousAt.preimage_mem_nhds hU)
  let r := δ / 2
  have hr : 0 < r := by dsimp only [r]; positivity
  let l := q - r
  let u := q + r
  have hl : l < q := by dsimp only [l]; linarith
  have hu : q < u := by dsimp only [u]; linarith
  have hΓ : ∀ t ∈ uIcc l u, saddleContour a t ∈ U := by
    intro t ht
    apply hδU
    rw [uIcc_of_le (hl.le.trans hu.le)] at ht
    rw [mem_ball, Real.dist_eq]
    apply abs_lt.mpr
    have htl := ht.1
    have htu := ht.2
    dsimp only [l, u, r] at htl htu
    constructor <;> linarith only [htl, htu, hδ]
  let R₀ := ∫ t in l..u, saddleArcRegularKernel a F (saddleContour a q) t
  let L := log (saddleContour a u - saddleContour a q) - log (saddleContour a l - saddleContour a q)
  let R := log (saddleContour a q - saddleContour a u) - log (saddleContour a q - saddleContour a l)
  let v := F (saddleContour a q)
  have hR₀ := (continuousAt_saddleArcRegularIntegral ha hF hU hK hΓ).tendsto
  refine ⟨r, hr, R₀ + v * L, R₀ + v * R, ?_, ?_, ?_⟩
  · apply ((hR₀.mono_left nhdsWithin_le_nhds).add
      ((hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (saddleLocalPole_minus_tendsto ha hl hu))).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (saddleArcCauchy_eq_regular_add ha hF (saddleMinusSide_off a hz) l u).symm
  · apply ((hR₀.mono_left nhdsWithin_le_nhds).add
      ((hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (saddleLocalPole_plus_tendsto ha hl hu))).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (saddleArcCauchy_eq_regular_add ha hF (saddlePlusSide_off a hz) l u).symm
  · calc
      _ = v * (R - L) := by ring
      _ = _ := by rw [show R - L = 2 * Real.pi * I from saddleLocalPole_trace_difference ha hl hu]; ring

end WP.Analysis.PainleveKapaevSaddleActual
