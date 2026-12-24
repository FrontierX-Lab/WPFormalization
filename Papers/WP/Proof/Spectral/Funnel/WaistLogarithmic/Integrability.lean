import Papers.WP.Proof.Spectral.Funnel.WaistLogarithmic.Series
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.WaistLog
open Complex Set MeasureTheory
open WP.V5.Spectral.ModelZeta

lemma waist_series_measurable (z : ℂ) : Measurable (fun s:ℝ=>waistLogSeries s z) := by
  unfold waistLogSeries
  apply Measurable.const_mul
  apply Measurable.tsum
  intro k
  fun_prop

lemma logarithmic_majorant_integrable (S C : ℝ) :
    IntegrableOn (fun s:ℝ=>C*(1+|Real.log s|)) (Ioc 0 S) volume := by
  have hlog : IntegrableOn Real.log (Ioc 0 S) volume :=
    (intervalIntegral.intervalIntegrable_log' (a:=0) (b:=S)).1
  have hf : volume (Ioc (0:ℝ) S)≠⊤ :=
    ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono Ioc_subset_Icc_self)
  exact ((integrableOn_const (s:=Ioc 0 S) (hs:=hf)).add hlog.abs).const_mul C

/-- Source integrability at the pinching endpoint, with the actual
sinh(s/2)/(4pi^2) weight. This is independent of any Selberg continuation prior. -/
theorem weighted_waist_series_integrable (S : ℝ) (z : ℂ) (hz : 0<z.re) :
    IntegrableOn (fun s:ℝ=>((Real.sinh (s/2)/(4*Real.pi^2):ℝ):ℂ)*waistLogSeries s z)
      (Ioc 0 S) volume := by
  let C := waistLogConstant z.re S
  let M := Real.sinh (S/2)/(4*Real.pi^2)
  have hm : Measurable (fun s:ℝ=>((Real.sinh (s/2)/(4*Real.pi^2):ℝ):ℂ)*waistLogSeries s z) :=
    (by fun_prop : Measurable (fun s:ℝ=>((Real.sinh (s/2)/(4*Real.pi^2):ℝ):ℂ))).mul
      (waist_series_measurable z)
  apply (logarithmic_majorant_integrable S (M*C)).mono' hm.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hw0 : 0≤Real.sinh (s/2)/(4*Real.pi^2) := by
    apply div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith [hs.1]))
    positivity
  have hM : 0≤M := by
    apply div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith [hs.1,hs.2]))
    positivity
  have hw : Real.sinh (s/2)/(4*Real.pi^2)≤M :=
    div_le_div_of_nonneg_right (Real.sinh_le_sinh.mpr (by linarith [hs.2])) (by positivity)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw0]
  have hb := waist_series_logarithmic_bound z.re S s hz hs.1 hs.2 z le_rfl
  have hp := mul_le_mul hw hb (norm_nonneg _) hM
  simpa only [C,mul_assoc] using hp

/-- The same actual Euler-product logarithmic derivative is integrable through
the pinching endpoint; s=0 has not been inserted into a punctured definition. -/
theorem weighted_waist_logDeriv_integrable (S : ℝ) (z : ℂ) (hz : 0<z.re) :
    IntegrableOn (fun s:ℝ=>((Real.sinh (s/2)/(4*Real.pi^2):ℝ):ℂ)*
      logDeriv (waistFactor s) z) (Ioc 0 S) volume := by
  apply (weighted_waist_series_integrable S z hz).congr_fun _ measurableSet_Ioc
  intro s hs
  dsimp only
  rw [waist_logDeriv_eq_source_series s hs.1 z hz]

end WP.V5.Spectral.WaistLog
