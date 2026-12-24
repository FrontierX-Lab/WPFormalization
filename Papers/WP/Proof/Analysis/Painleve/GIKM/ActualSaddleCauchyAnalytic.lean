import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourGeometry
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Genuine off-contour analytic Cauchy model and explicitly separated normalization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveKapaevSaddleActual
open Complex Set Filter Metric MeasureTheory Matrix
open PainleveSpectralActual
open scoped Topology Matrix.Norms.Elementwise

def saddleOffContour (a : ℝ) : Set ℂ := (range (saddleContour a))ᶜ
def saddleCurveDistance (a : ℝ) (z : ℂ) : ℝ := infDist z (range (saddleContour a))
def saddleKernel (a : ℝ) (z : ℂ) (q : ℝ) : ℂ :=
  actualSaddleIntegrand a q / (saddleContour a q - z)

def saddleKernelDeriv (a : ℝ) (z : ℂ) (q : ℝ) : ℂ :=
  actualSaddleIntegrand a q / (saddleContour a q - z) ^ 2

lemma saddleOffContour_isOpen {a : ℝ} (ha : 0 < a) : IsOpen (saddleOffContour a) :=
  (saddleContour_isClosed_range ha).isOpen_compl

lemma saddleCurveDistance_pos {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ saddleOffContour a) :
    0 < saddleCurveDistance a z := by
  exact (saddleContour_isClosed_range ha).notMem_iff_infDist_pos (range_nonempty _) |>.mp hz

lemma saddleCurveDistance_le (a : ℝ) (z : ℂ) (q : ℝ) :
    saddleCurveDistance a z ≤ ‖saddleContour a q - z‖ := by
  simpa only [saddleCurveDistance, dist_eq_norm, norm_sub_rev] using
    (infDist_le_dist_of_mem (x := z) (show saddleContour a q ∈ range (saddleContour a) from
      ⟨q, rfl⟩))

lemma saddleKernel_measurable {a : ℝ} (ha : 0 < a) (z : ℂ) :
    AEStronglyMeasurable (saddleKernel a z) := by
  exact ((actualSaddleIntegrand_continuous ha).measurable.div
    ((saddleContour_continuous a).measurable.sub_const z)).aestronglyMeasurable

lemma saddleKernelDeriv_measurable {a : ℝ} (ha : 0 < a) (z : ℂ) :
    AEStronglyMeasurable (saddleKernelDeriv a z) := by
  exact ((actualSaddleIntegrand_continuous ha).measurable.div
    (((saddleContour_continuous a).measurable.sub_const z).pow_const 2)).aestronglyMeasurable

lemma saddleKernel_bound {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ saddleOffContour a) (q : ℝ) :
    ‖saddleKernel a z q‖ ≤ ‖actualSaddleIntegrand a q‖ / saddleCurveDistance a z := by
  rw [saddleKernel, norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (saddleCurveDistance_pos ha hz)
    (saddleCurveDistance_le a z q)

lemma saddleKernel_integrable {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ saddleOffContour a) :
    Integrable (saddleKernel a z) :=
  ((actualSaddleIntegrand_integrable ha).norm.div_const (saddleCurveDistance a z)).mono'
    (saddleKernel_measurable ha z) (ae_of_all _ (saddleKernel_bound ha hz))

lemma saddleKernel_hasDerivAt {a : ℝ} {z : ℂ} (hz : z ∈ saddleOffContour a) (q : ℝ) :
    HasDerivAt (fun w : ℂ => saddleKernel a w q) (saddleKernelDeriv a z q) z := by
  have hn : saddleContour a q - z ≠ 0 := by
    intro he
    exact hz ⟨q, sub_eq_zero.mp he⟩
  apply ((hasDerivAt_const z (actualSaddleIntegrand a q)).div
    ((hasDerivAt_id z).const_sub (saddleContour a q)) hn).congr_deriv
  dsimp [saddleKernelDeriv]
  ring

lemma saddleKernel_local_lower {a : ℝ} (_ha : 0 < a) {z : ℂ}
    (_hz : z ∈ saddleOffContour a) {w : ℂ}
    (hw : w ∈ ball z (saddleCurveDistance a z / 2)) (q : ℝ) :
    saddleCurveDistance a z / 2 ≤ ‖saddleContour a q - w‖ := by
  have hd := saddleCurveDistance_le a z q
  have ht := norm_sub_le (saddleContour a q - w) (z - w)
  have he : saddleContour a q - w - (z - w) = saddleContour a q - z := by ring
  rw [he] at ht
  have hdist : ‖z - w‖ < saddleCurveDistance a z / 2 := by
    simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using hw
  linarith

lemma saddleKernel_local_off {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ saddleOffContour a) {w : ℂ}
    (hw : w ∈ ball z (saddleCurveDistance a z / 2)) : w ∈ saddleOffContour a := by
  rintro ⟨q, hq⟩
  have hh := saddleKernel_local_lower ha hz hw q
  rw [hq, sub_self, norm_zero] at hh
  linarith [saddleCurveDistance_pos ha hz]

/-- Actual derivative under the original integral, with a supplied true distance neighborhood. -/
theorem actualSaddleCauchy_hasDerivAt {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ saddleOffContour a) :
    HasDerivAt (actualSaddleCauchy a) (∫ q : ℝ, saddleKernelDeriv a z q) z := by
  let d := saddleCurveDistance a z
  have hd : 0 < d := saddleCurveDistance_pos ha hz
  have hbound : ∀ᵐ q : ℝ, ∀ w ∈ ball z (d / 2),
      ‖saddleKernelDeriv a w q‖ ≤ ‖actualSaddleIntegrand a q‖ / (d / 2) ^ 2 := by
    apply ae_of_all
    intro q w hw
    rw [saddleKernelDeriv, norm_div, norm_pow]
    apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (saddleKernel_local_lower ha hz hw q) 2
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds z (by positivity : (0 : ℝ) < d / 2))
    (Eventually.of_forall (saddleKernel_measurable ha)) (saddleKernel_integrable ha hz)
    (saddleKernelDeriv_measurable ha z) hbound
    ((actualSaddleIntegrand_integrable ha).norm.div_const ((d / 2) ^ 2))
    (ae_of_all _ (fun q w hw => saddleKernel_hasDerivAt (saddleKernel_local_off ha hz hw) q))
  exact hh.2

/-- Analyticity of the SAME actual Cauchy integral at every genuine off-curve point. -/
theorem actualSaddleCauchy_analytic {a : ℝ} (ha : 0 < a) :
    AnalyticOnNhd ℂ (actualSaddleCauchy a) (saddleOffContour a) := by
  apply DifferentiableOn.analyticOnNhd _ (saddleOffContour_isOpen ha)
  intro z hz
  exact (actualSaddleCauchy_hasDerivAt ha hz).differentiableAt.differentiableWithinAt

theorem actualSaddleModel_analytic {a : ℝ} (ha : 0 < a) (s : ℂ) :
    AnalyticOnNhd ℂ (actualSaddleModel a s) (saddleOffContour a) := by
  intro z hz
  exact analyticAt_const.add ((analyticAt_const.mul
    (actualSaddleCauchy_analytic ha z hz)).smul analyticAt_const)

lemma actualSaddleCauchy_distance_bound {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ saddleOffContour a) :
    ‖actualSaddleCauchy a z‖ ≤ (∫ q : ℝ, ‖actualSaddleIntegrand a q‖) /
      saddleCurveDistance a z := by
  apply (norm_integral_le_of_norm_le
    ((actualSaddleIntegrand_integrable ha).norm.div_const (saddleCurveDistance a z))
    (ae_of_all _ (saddleKernel_bound ha hz))).trans_eq
  rw [integral_div]

/-- Uniform actual cone estimate, not a full off-curve infinity claim. -/
theorem actualSaddleCauchy_separated_bound {a η : ℝ} (ha : 0 < a) (hη : 0 < η)
    {z : ℂ} (hz : z ∈ saddleOffContour a) (hz0 : z ≠ 0)
    (hsep : η * ‖z‖ ≤ saddleCurveDistance a z) :
    ‖actualSaddleCauchy a z‖ ≤ (∫ q : ℝ, ‖actualSaddleIntegrand a q‖) / (η * ‖z‖) := by
  apply (actualSaddleCauchy_distance_bound ha hz).trans
  exact div_le_div_of_nonneg_left
    (integral_nonneg_of_ae (ae_of_all _ (fun _ => norm_nonneg _)))
    (mul_pos hη (norm_pos_iff.mpr hz0)) hsep

/-- The precise explicitly separated off-curve normalization filter. -/
def saddleSeparatedInfinity (a η : ℝ) : Filter ℂ := cocompact ℂ ⊓
  𝓟 {z : ℂ | z ∈ saddleOffContour a ∧ η * ‖z‖ ≤ saddleCurveDistance a z}

/-- Only the explicitly separated cone; no all-off-curve normalization is inferred. -/
theorem actualSaddleCauchy_separated_tendsto {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    Tendsto (actualSaddleCauchy a) (saddleSeparatedInfinity a η) (𝓝 0) := by
  let J := ∫ q : ℝ, ‖actualSaddleIntegrand a q‖
  have hn : Tendsto (fun z : ℂ => ‖z‖) (saddleSeparatedInfinity a η) atTop :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
  have hi : Tendsto (fun z : ℂ => J / η * ‖z‖⁻¹)
      (saddleSeparatedInfinity a η) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hn).const_mul (J / η)
  have hmem : ∀ᶠ z in saddleSeparatedInfinity a η,
      z ∈ saddleOffContour a ∧ η * ‖z‖ ≤ saddleCurveDistance a z := by
    exact (show ∀ᶠ z in 𝓟 {z : ℂ | z ∈ saddleOffContour a ∧
      η * ‖z‖ ≤ saddleCurveDistance a z}, z ∈ saddleOffContour a ∧
        η * ‖z‖ ≤ saddleCurveDistance a z by simp).filter_mono inf_le_right
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hi
  filter_upwards [hmem, hn.eventually_gt_atTop 0] with z hz hz0
  apply (actualSaddleCauchy_separated_bound ha hη hz.1 (norm_pos_iff.mp hz0) hz.2).trans_eq
  dsimp [J]
  ring

theorem actualSaddleModel_separated_tendsto {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (s : ℂ) :
    Tendsto (actualSaddleModel a s) (saddleSeparatedInfinity a η) (𝓝 1) := by
  have hh := ((actualSaddleCauchy_separated_tendsto ha hη).const_mul
    (s / ((4 : ℂ) * (Real.pi : ℂ) * I))).smul_const (saddleModelMatrix a)
  convert! tendsto_const_nhds.add hh using 1
  simp only [mul_zero, zero_smul, add_zero]

end WP.Analysis.PainleveKapaevSaddleActual
