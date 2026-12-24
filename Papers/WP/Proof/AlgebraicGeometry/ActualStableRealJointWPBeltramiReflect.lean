import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiReflection

/-! Real-linear extension of a disk coefficient by Schwarz reflection. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology ContDiff ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

def reflectValue (μ : Coeff) (z : ℂ) : ℂ :=
  if ‖z‖ < 1 then μ z else (z / conj z) ^ 2 * conj (μ ((conj z)⁻¹))

theorem reflect_bound (μ : Coeff) : ∀ᵐ z, ‖reflectValue μ z‖ ≤ ‖μ‖ := by
  have h : ∀ᵐ z, ‖μ z‖ ≤ ‖μ‖ := by
    filter_upwards [enorm_ae_le_eLpNormEssSup μ volume] with z hz
    have ht := Lp.eLpNorm_ne_top μ
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable μ)] at ht
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable μ)]
    simpa using ENNReal.toReal_mono ht hz
  filter_upwards [h, reflecting h] with z hz hz'
  by_cases hn : ‖z‖ < 1
  · simpa [reflectValue, hn] using hz
  · have hne : ‖z‖ ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_of_not_gt hn)).ne'
    simpa [reflectValue, hn, norm_mul, norm_div, norm_pow, div_self hne] using hz'

theorem reflect_mem (μ : Coeff) : MemLp (reflectValue μ) ∞ volume := by
  apply memLp_top_of_bound _ _ (reflect_bound μ)
  have hm : Measurable μ := (Lp.stronglyMeasurable μ).measurable
  apply Measurable.aestronglyMeasurable
  unfold reflectValue
  refine Measurable.ite (measurableSet_lt measurable_norm measurable_const) hm ?_
  fun_prop

private def imageCoeff (μ : Coeff) : Coeff := (reflect_mem μ).toLp _

private theorem imageCoeff_ae (μ : Coeff) : imageCoeff μ =ᵐ[volume] reflectValue μ :=
  (reflect_mem μ).coeFn_toLp

private def imageLinear : Coeff →ₗ[ℝ] Coeff where
  toFun := imageCoeff
  map_add' μ ν := by
    apply Lp.ext
    filter_upwards [imageCoeff_ae (μ + ν), imageCoeff_ae μ, imageCoeff_ae ν,
      Lp.coeFn_add (imageCoeff μ) (imageCoeff ν), Lp.coeFn_add μ ν,
      reflecting (Lp.coeFn_add μ ν)] with z h hμ hν h' ha hb
    rw [h, h', Pi.add_apply, hμ, hν]
    unfold reflectValue
    rw [ha, hb]
    by_cases hz : ‖z‖ < 1 <;> simp [hz, mul_add]
  map_smul' c μ := by
    apply Lp.ext
    filter_upwards [imageCoeff_ae (c • μ), imageCoeff_ae μ, Lp.coeFn_smul c (imageCoeff μ),
      Lp.coeFn_smul c μ, reflecting (Lp.coeFn_smul c μ)] with z h hμ h' ha hb
    change imageCoeff (c • μ) z = (c • imageCoeff μ) z
    rw [h, h', Pi.smul_apply, hμ]
    by_cases hz : ‖z‖ < 1 <;> simp [reflectValue, hz, ha, hb, Complex.real_smul, mul_left_comm]

private theorem imageLinear_contract (μ : Coeff) : ‖imageLinear μ‖ ≤ ‖μ‖ := by
  change ‖(reflect_mem μ).toLp _‖ ≤ _
  rw [Lp.norm_toLp, eLpNorm_exponent_top (reflect_mem μ).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound (reflect_bound μ))).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg μ))

def reflect : Coeff →L[ℝ] Coeff :=
  imageLinear.mkContinuous 1 fun μ => by simpa using imageLinear_contract μ

theorem reflect_contract (μ : Coeff) : ‖reflect μ‖ ≤ ‖μ‖ := imageLinear_contract μ

theorem reflect_ae (μ : Coeff) : reflect μ =ᵐ[volume] fun z =>
    if ‖z‖ < 1 then μ z else (z / conj z) ^ 2 * conj (μ ((conj z)⁻¹)) :=
  imageCoeff_ae μ

theorem reflect_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : E → Coeff} {x : E} (h : AnalyticAt ℝ μ x) :
    AnalyticAt ℝ (reflect ∘ μ) x :=
  (reflect.analyticAt _).comp h

theorem reflect_support {μ : Coeff} {r : ℝ} (hr : 0 < r)
    (h : ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ z = 0) :
    ∀ᵐ z, z ∉ closedBall (0 : ℂ) (1 + r⁻¹) → reflect μ z = 0 := by
  filter_upwards [reflect_ae μ, reflecting h] with z hz h'
  intro ho
  have hn : 1 + r⁻¹ < ‖z‖ := by simpa [mem_closedBall] using ho
  have hp : 0 < ‖z‖ := (show 0 < 1 + r⁻¹ by positivity).trans hn
  have hi : ‖z‖⁻¹ < r := (inv_lt_comm₀ hp hr).mpr (by linarith)
  have hl : ¬ ‖z‖ < 1 := by linarith [inv_pos.mpr hr]
  simp [hz, hl, h' (by simpa [mem_ball] using hi)]

end WP.Analysis.PlanarRegularity.Beltrami
