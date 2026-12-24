import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

noncomputable section
open scoped ENNReal
open MeasureTheory Set Metric
namespace WP.Geometry.HyperbolicArea

/-- Polar integration for a radial nonnegative function on an actual complex disk. -/
theorem lintegral_radial_ball (R:ℝ) (F:ℝ→ℝ≥0∞) (hF:Measurable F) :
    (∫⁻z:ℂ in Metric.ball 0 R,F ‖z‖)=
      ENNReal.ofReal (2*Real.pi) * ∫⁻x:ℝ in Ioo 0 R,ENNReal.ofReal x * F x := by
  rw [←lintegral_indicator measurableSet_ball,
    ←Complex.lintegral_comp_polarCoord_symm]
  have he : (∫⁻p:ℝ×ℝ in polarCoord.target,
      ENNReal.ofReal p.1 • (Metric.ball (0:ℂ) R).indicator (fun z => F ‖z‖) (Complex.polarCoord.symm p)) =
    ∫⁻p:ℝ×ℝ in polarCoord.target,
      (Iio R ×ˢ (univ:Set ℝ)).indicator (fun p => ENNReal.ofReal p.1 * F p.1) p := by
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hpos : 0<p.1 := hp.1
    simp only [smul_eq_mul, indicator, mem_ball, dist_zero_right,
      Complex.norm_polarCoord_symm, abs_of_pos hpos, mem_prod, mem_Iio, mem_univ, and_true]
    split_ifs <;> simp
  rw [he,setLIntegral_indicator (measurableSet_Iio.prod MeasurableSet.univ)]
  have hs : (Iio R ×ˢ (univ:Set ℝ)) ∩ polarCoord.target =
      Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    simp only [mem_inter_iff,mem_prod,mem_Iio,mem_univ, and_true,polarCoord_target,mem_Ioi,mem_Ioo]
    tauto
  rw [hs]
  change (∫⁻p:ℝ×ℝ in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 * F p.1 ∂volume.prod volume)=_
  rw [setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,
    sub_neg_eq_add,←two_mul Real.pi]
  rw [lintegral_mul_const _ (by fun_prop)]
  exact mul_comm _ _

lemma one_sub_sq_pos_on_Icc (R x:ℝ) (hR:R<1) (hx:x∈Icc 0 R) : 0<1-x^2 := by
  nlinarith [hx.1,hx.2]

theorem poincare_radial_integral (R:ℝ) (hR0:0≤R) (hR1:R<1) :
    (∫⁻x:ℝ in Ioo 0 R, ENNReal.ofReal (4*x/(1-x^2)^2))=
      ENNReal.ofReal (2*R^2/(1-R^2)) := by
  have hc : ContinuousOn (fun x:ℝ => 4*x/(1-x^2)^2) (Icc 0 R) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    exact pow_ne_zero 2 (ne_of_gt (one_sub_sq_pos_on_Icc R x hR1 hx))
  have hi : IntervalIntegrable (fun x:ℝ => 4*x/(1-x^2)^2) volume 0 R :=
    (by simpa only [uIcc_of_le hR0] using hc : ContinuousOn _ (uIcc 0 R)).intervalIntegrable
  have hd (x:ℝ) (hx:x∈uIcc 0 R) :
      HasDerivAt (fun t:ℝ => 2/(1-t^2)) (4*x/(1-x^2)^2) x := by
    have hx' : x∈Icc 0 R := by simpa only [uIcc_of_le hR0] using hx
    have h := (hasDerivAt_const x (2:ℝ)).div
      ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2))
      (ne_of_gt (one_sub_sq_pos_on_Icc R x hR1 hx'))
    convert h using 1
    · rfl
    · dsimp
      ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have hf : (∫x in Ioo 0 R,4*x/(1-x^2)^2)=2*R^2/(1-R^2) := by
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hR0,he]
    simp only [zero_pow (by decide : 2≠0),sub_zero,div_one]
    field_simp [ne_of_gt (one_sub_sq_pos_on_Icc R R hR1 ⟨hR0,le_rfl⟩)]
    ring
  rw [←ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hR0).mp hi)]
  · rw [hf]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact div_nonneg (mul_nonneg (by norm_num) hx.1.le) (sq_nonneg _)

theorem poincare_density_integral_disk (R:ℝ) (hR0:0≤R) (hR1:R<1) :
    (∫⁻z:ℂ in Metric.ball 0 R,ENNReal.ofReal (4/(1-‖z‖^2)^2))=
      ENNReal.ofReal (4*Real.pi*R^2/(1-R^2)) := by
  rw [lintegral_radial_ball R (fun x => ENNReal.ofReal (4/(1-x^2)^2)) (by fun_prop)]
  have he : (∫⁻x:ℝ in Ioo 0 R, ENNReal.ofReal x*ENNReal.ofReal (4/(1-x^2)^2))=
      ∫⁻x:ℝ in Ioo 0 R,ENNReal.ofReal (4*x/(1-x^2)^2) := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only
    rw [←ENNReal.ofReal_mul hx.1.le]
    congr 1
    ring
  rw [he,poincare_radial_integral R hR0 hR1,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end WP.Geometry.HyperbolicArea
