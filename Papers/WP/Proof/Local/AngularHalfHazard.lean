import Papers.WP.Proof.Local.AngularStationaryIntegral
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualStationaryHalfCutMass
import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedCutProduct.EarliestCut

/-! The conditional probability of cutting off the current step at the half-angle. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

open FixedCutProduct StationaryNoncoboundary
open RootCone

def halfHazard (x : SpineType) :=
  if x.val ≤ halfType.val then H halfType / H x else 0

theorem measurable_halfHazard : Measurable halfHazard := by
  unfold halfHazard
  exact Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const)
    (measurable_const.div (actual_H_continuous.measurable.comp measurable_subtype_coe))
    measurable_const

theorem halfHazard_mem (x : SpineType) : halfHazard x ∈ Icc (0 : ℝ) 1 := by
  unfold halfHazard
  split_ifs with hx
  · have hn := div_nonneg (criticalH_native_pos _ halfType.property).le
      (criticalH_native_pos _ x.property).le
    obtain ⟨S⟩ := classical_spine_source_exists x
    have hp := source_root_cone_mass x halfType hx S
    have hm : coneFactor x halfType ≤ 1 := hp.symm.trans_le prob_le_one
    unfold coneFactor at hm
    exact ⟨hn, (ENNReal.ofReal_le_one).mp hm⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem halfHazard_integrable : Integrable halfHazard actualStationaryMeasure := by
  apply Integrable.of_bound measurable_halfHazard.aestronglyMeasurable 1
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (halfHazard_mem x).1]
  exact (halfHazard_mem x).2

theorem halfHazard_mean :
    (∫ x, halfHazard x ∂actualStationaryMeasure) =
      J0 (firstJ₀Zero / 2) ^ 2 / |Real.cos firstJ₀Zero| := by
  rw [stationary_integral_real measurable_halfHazard,← actual_stationary_halfCut_bessel,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le (half_pos Real.pi_pos).le, ← restrict_Ico_eq_restrict_Ioc]
  have hi : Ico (0 : ℝ) Real.pi ∩ Iic (Real.pi/2) = Icc 0 (Real.pi/2) := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Icc,mem_Ico]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_lt
      (half_lt_self Real.pi_pos)⟩,h.2⟩⟩
  rw [← integral_Icc_eq_integral_Ioc, ← hi, inter_comm,
    ← Measure.restrict_restrict measurableSet_Iic,
    ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  rw [validAngle_of_valid _ ht]
  simp only [halfHazard,halfType,indicator,mem_Iic,mul_ite,mul_zero]

end WP.V5.Brownian.BC.StationaryLabelPair
