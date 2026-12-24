import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineKernel.ActualStationarity

/-! Positive stationary mass on both literal half-angle regions. These are
proved properties of the SAME Bessel-normalized measure, not law fields. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.SpineCut
open SpineKernel StationaryAnalytic AnalyticClosure BC.CoefficientRoot

lemma stationary_density_pos (t : ℝ) (ht : t∈Ioo 0 Real.pi) :
    0<stationaryTypeDensity t := by
  unfold stationaryTypeDensity
  have hH:=criticalH_native_pos t ⟨ht.1.le,ht.2⟩
  have hF:=criticalF_native_pos (Real.pi-t)
    (show Real.pi-t∈Icc (0:ℝ) Real.pi from ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  rw [(actual_H_hasDerivAt (Real.pi-t)).deriv]
  exact div_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg hH (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) (by linarith [ht.2])) hF))
    actual_cos_first_zero_neg

lemma stationary_interval_pos (a b : ℝ) (ha : 0≤a) (hb : b≤Real.pi) (hab : a<b) :
    0<stationaryTypeMeasure (Ioo a b) := by
  have hf:=actual_stationary_density_continuous.measurable.ennreal_ofReal
  rw [stationaryTypeMeasure,withDensity_apply _ measurableSet_Ioo]
  apply (setLIntegral_pos_iff hf).mpr
  have hsub : Ioo a b ⊆ Ico (0:ℝ) Real.pi := fun t ht=>
    ⟨ha.trans ht.1.le,ht.2.trans_le hb⟩
  have hvol : 0<(volume.restrict (Ico (0:ℝ) Real.pi)) (Ioo a b) := by
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr hsub,Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  apply hvol.trans_le
  apply measure_mono
  intro t ht
  refine ⟨?_,ht⟩
  exact ENNReal.ofReal_ne_zero_iff.mpr
    (stationary_density_pos t ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩)

def lowTypes : Set SpineType := {t | t.val≤Real.pi/2}
def highTypes : Set SpineType := {t | Real.pi/2≤t.val}

lemma measurableSet_lowTypes : MeasurableSet lowTypes :=
  measurableSet_le measurable_subtype_coe measurable_const
lemma measurableSet_highTypes : MeasurableSet highTypes :=
  measurableSet_le measurable_const measurable_subtype_coe

lemma stationary_low_pos : 0<actualStationaryMeasure lowTypes := by
  rw [actualStationaryMeasure_apply]
  have h:=stationary_interval_pos 0 (Real.pi/2) le_rfl (by linarith [Real.pi_pos]) (by positivity)
  apply h.trans_le
  apply measure_mono
  intro t ht
  exact ⟨⟨t,ht.1.le,by linarith [ht.2,Real.pi_pos]⟩,ht.2.le,rfl⟩

lemma stationary_high_pos : 0<actualStationaryMeasure highTypes := by
  rw [actualStationaryMeasure_apply]
  have h:=stationary_interval_pos (Real.pi/2) Real.pi (by positivity) le_rfl (by linarith [Real.pi_pos])
  apply h.trans_le
  apply measure_mono
  intro t ht
  exact ⟨⟨t,by linarith [ht.1,Real.pi_pos],ht.2⟩,ht.1.le,rfl⟩

end WP.V5.Brownian.SpineCut
