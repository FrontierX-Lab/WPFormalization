import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalDictionary.SplitTransition
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualSpineProbabilities
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryLabelPair.Erasure

/-! The exact stationary mass of a split across the original half-angle
cut. The angular measure retains the original mass of a single orientation. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.StationaryAnalytic WP.V5.Brownian.TerminalDictionary
open WP.V5.Brownian.AnalyticClosure CoefficientRoot StationaryLabelPair

private def halfSpineType : SpineType :=
  ⟨Real.pi / 2, by constructor <;> linarith [Real.pi_pos]⟩

private theorem splitAngleMeasure_univ (θ : SpineType) :
    splitAngleMeasure θ.val univ = (2 : ℝ≥0∞)⁻¹ := by
  let _ := spine_density_probabilities_proved.2 θ
  have h := split_transition_lintegral θ (fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [lintegral_const, mul_one, measure_univ] at h
  have hc := congrArg ((2 : ℝ≥0∞)⁻¹ * ·) h
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul, mul_one] using hc

/-- At an actual angle at or below the cut, the oriented split with
sum above the cut is a scalar multiple of the original half-type split. -/
theorem actual_oriented_halfCut_mass (θ : SpineType) (hθ : θ.val ≤ Real.pi / 2) :
    splitAngleMeasure θ.val {ab | Real.pi / 2 < ab.1 + ab.2} =
      ENNReal.ofReal (H (Real.pi / 2) / H θ.val) * (2 : ℝ≥0∞)⁻¹ := by
  let E : Set (ℝ × ℝ) := {ab | Real.pi / 2 < ab.1 + ab.2}
  let c := H (Real.pi / 2) / H θ.val
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
  have hH := criticalH_native_pos θ.val θ.property
  have hHhalf := criticalH_native_pos halfSpineType.val halfSpineType.property
  have hc : 0 ≤ c := div_nonneg hHhalf.le hH.le
  rw [← splitAngleMeasure_univ halfSpineType]
  change splitAngleMeasure θ.val E = ENNReal.ofReal c * splitAngleMeasure halfSpineType.val univ
  rw [splitAngleMeasure, splitAngleMeasure, withDensity_apply _ hE,
    withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← lintegral_indicator hE]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro ab
  by_cases hd : ab ∈ E
  · rw [indicator_of_mem hd]
    have hhalf : halfSpineType.val < ab.1 + ab.2 := hd
    have hstrict : θ.val < ab.1 + ab.2 := hθ.trans_lt hd
    unfold orientedSplitDensity
    simp only [hhalf, hstrict, true_and]
    split
    · rw [← ENNReal.ofReal_mul hc]
      congr 1
      change Fcrit ab.1 * H ab.2 / H θ.val =
        (H (Real.pi / 2) / H θ.val) * (Fcrit ab.1 * H ab.2 / H (Real.pi / 2))
      have hp : H (Real.pi / 2) ≠ 0 := hHhalf.ne'
      field_simp
    · simp
  · rw [indicator_of_notMem hd]
    have h' : ¬halfSpineType.val < ab.1 + ab.2 := hd
    simp [orientedSplitDensity, h']

/-- The genuine full step, with its two orientations and its attached
finite tree, crosses a strict half-angle cut with the corresponding
actual angular probability. -/
theorem actual_fullStep_halfCut_mass (θ : SpineType) (hθ : θ.val ≤ Real.pi / 2) :
    spineStepMeasure θ.val {s | Real.pi / 2 < finiteType s + continuationType s} =
      ENNReal.ofReal (H (Real.pi / 2) / H θ.val) := by
  let E : Set (ℝ × ℝ) := {ab | Real.pi / 2 < ab.2 + ab.1}
  let D : Set (ℝ × ℝ) := {ab | Real.pi / 2 < ab.1 + ab.2}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_snd.add measurable_fst)
  have hD : MeasurableSet D := measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
  have hEvent : MeasurableSet {s : SpineStep |
      Real.pi / 2 < finiteType s + continuationType s} := hE.preimage measurable_labelPair
  have hIndicator : (fun s : SpineStep => E.indicator (fun _ => 1 : (ℝ × ℝ) → ℝ≥0∞)
      (labelPair s)) =
      {s | Real.pi / 2 < finiteType s + continuationType s}.indicator (fun _ => 1) :=
    rfl
  have hSwap : (fun ab : ℝ × ℝ => E.indicator (fun _ => 1 : (ℝ × ℝ) → ℝ≥0∞) ab.swap) =
      D.indicator (fun _ => 1) := rfl
  have hIntegral : spineStepMeasure θ.val {s | Real.pi / 2 < finiteType s + continuationType s} =
      ∫⁻ s, E.indicator (fun _ => 1) (labelPair s) ∂spineStepMeasure θ.val := by
    rw [← lintegral_indicator_one hEvent]
    exact lintegral_congr (fun s => (congrFun hIndicator s).symm)
  have hLin : lintegral (splitAngleMeasure θ.val) (D.indicator (fun _ => 1)) =
      splitAngleMeasure θ.val D := lintegral_indicator_one hD
  rw [hIntegral, actual_step_pair_lintegral θ.val _ (measurable_const.indicator hE), hSwap,
    hLin, actual_oriented_halfCut_mass θ hθ]
  rw [mul_left_comm, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), mul_one]

/-- The actual stationary angle density, weighted by the cut probability,
gives the Bessel expression of the half-angle cut rate. -/
theorem actual_stationary_halfCut_bessel :
    (∫ θ : ℝ in 0..(Real.pi / 2), stationaryTypeDensity θ * (H (Real.pi / 2) / H θ)) =
      (J0 (WP.firstJ₀Zero / 2)) ^ 2 / |Real.cos WP.firstJ₀Zero| := by
  have hHalf : H (Real.pi / 2) = J0 (WP.firstJ₀Zero / 2) := by
    unfold H
    congr 1
    field_simp
  have hEq :
      (∫ θ : ℝ in 0..(Real.pi / 2), stationaryTypeDensity θ * (H (Real.pi / 2) / H θ)) =
      ∫ θ : ℝ in 0..(Real.pi / 2),
        (H (Real.pi / 2) / Real.cos WP.firstJ₀Zero) * deriv H (Real.pi - θ) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le (show (0 : ℝ) ≤ Real.pi / 2 by positivity)] at hθ
    have hθπ : θ < Real.pi := lt_of_le_of_lt hθ.2 (by linarith [Real.pi_pos])
    have hH := criticalH_native_pos θ ⟨hθ.1, hθπ⟩
    unfold stationaryTypeDensity
    field_simp
  rw [hEq, intervalIntegral.integral_const_mul]
  have hFlip := intervalIntegral.integral_comp_sub_left
    (deriv H) Real.pi (a := 0) (b := Real.pi / 2)
  rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, sub_zero] at hFlip
  rw [hFlip]
  have hFTC : (∫ θ in (Real.pi / 2)..Real.pi, deriv H θ) =
      H Real.pi - H (Real.pi / 2) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => by simpa only [(actual_H_hasDerivAt θ).deriv] using actual_H_hasDerivAt θ)
      (actual_H_deriv_continuous.intervalIntegrable _ _)
  rw [hFTC, actual_H_pi_zero, zero_sub, abs_of_neg actual_cos_first_zero_neg, ← hHalf]
  ring

/-- The exact sum-of-angles threshold is null for the full oriented
step, including its original attached finite tree. -/
theorem actual_fullStep_angleSum_singleton_null (θ : SpineType) (a : ℝ) :
    spineStepMeasure θ.val {s | finiteType s + continuationType s = a} = 0 := by
  let E : Set (ℝ × ℝ) := {ab | ab.2 + ab.1 = a}
  let D : Set (ℝ × ℝ) := {ab | ab.1 + ab.2 = a}
  have hE : MeasurableSet E :=
    measurableSet_eq_fun (measurable_snd.add measurable_fst) measurable_const
  have hD : MeasurableSet D :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  have hEvent : MeasurableSet {s : SpineStep |
      finiteType s + continuationType s = a} := hE.preimage measurable_labelPair
  have hVol : (volume : Measure (ℝ × ℝ)) D = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hD]
    have hSingle (x : ℝ) : Prod.mk x ⁻¹' D = {a - x} := by
      ext y
      change (x + y = a) ↔ y = a - x
      constructor <;> intro h <;> linarith
    simp only [hSingle, measure_singleton, lintegral_zero]
  have hNull : splitAngleMeasure θ.val D = 0 :=
    withDensity_absolutelyContinuous _ _ hVol
  have hIntegral : spineStepMeasure θ.val {s | finiteType s + continuationType s = a} =
      ∫⁻ s, E.indicator (fun _ => 1) (labelPair s) ∂spineStepMeasure θ.val := by
    rw [← lintegral_indicator_one hEvent]
    rfl
  have hSwap : (fun ab : ℝ × ℝ => E.indicator (fun _ => 1 : (ℝ × ℝ) → ℝ≥0∞) ab.swap) =
      D.indicator (fun _ => 1) := rfl
  have hLin : lintegral (splitAngleMeasure θ.val) (D.indicator (fun _ => 1)) =
      splitAngleMeasure θ.val D := lintegral_indicator_one hD
  rw [hIntegral, actual_step_pair_lintegral θ.val _ (measurable_const.indicator hE), hSwap,
    hLin, hNull, mul_zero]

/-- The literal weak inequality defining the cut has the same mass as
the strict cut formula. -/
theorem actual_fullStep_literalHalfCut_mass (θ : SpineType) (hθ : θ.val ≤ Real.pi / 2) :
    spineStepMeasure θ.val {s | Real.pi / 2 ≤ finiteType s + continuationType s} =
      ENNReal.ofReal (H (Real.pi / 2) / H θ.val) := by
  rw [← actual_fullStep_halfCut_mass θ hθ]
  have hLower : spineStepMeasure θ.val {s | Real.pi / 2 < finiteType s + continuationType s} ≤
      spineStepMeasure θ.val {s | Real.pi / 2 ≤ finiteType s + continuationType s} :=
    measure_mono (fun s hs =>
      (show Real.pi / 2 ≤ finiteType s + continuationType s from le_of_lt hs))
  refine le_antisymm ?_ hLower
  have hSub : {s : SpineStep | Real.pi / 2 ≤ finiteType s + continuationType s} ⊆
      {s | Real.pi / 2 < finiteType s + continuationType s} ∪
        {s | finiteType s + continuationType s = Real.pi / 2} := by
    intro s hs
    change Real.pi / 2 ≤ finiteType s + continuationType s at hs
    rcases lt_or_eq_of_le hs with hs | hs
    · exact Or.inl hs
    · exact Or.inr hs.symm
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans_eq (by
    rw [actual_fullStep_angleSum_singleton_null θ (Real.pi / 2), add_zero]))

/-- Stationary incoming angle and its actual full step, with the cut
tested on the incoming angle and the outgoing angle sum. -/
def actualStationaryStrictHalfCutMass : ℝ≥0∞ :=
  ∫⁻ θ : SpineType in {θ | θ.val ≤ Real.pi / 2},
    spineStepMeasure θ.val {s | Real.pi / 2 < finiteType s + continuationType s}
      ∂SpineKernel.actualStationaryMeasure

/-- The actual stationary strict half-angle cut has the Bessel mass of
the original stationary and full-step measures. -/
theorem actualStationaryStrictHalfCutMass_eq :
    actualStationaryStrictHalfCutMass =
      ENNReal.ofReal ((J0 (WP.firstJ₀Zero / 2)) ^ 2 / |Real.cos WP.firstJ₀Zero|) := by
  let L : Set SpineType := {θ | θ.val ≤ Real.pi / 2}
  let E : Set ℝ := Icc 0 (Real.pi / 2)
  let c := H (Real.pi / 2)
  let g (θ : ℝ) := ENNReal.ofReal (c / H θ)
  let d (θ : ℝ) := ENNReal.ofReal (stationaryTypeDensity θ)
  let G (θ : ℝ) := stationaryTypeDensity θ * (c / H θ)
  have hL : MeasurableSet L := measurableSet_le measurable_subtype_coe measurable_const
  have hE : MeasurableSet E := measurableSet_Icc
  have hg : Measurable g := (measurable_const.div actual_H_continuous.measurable).ennreal_ofReal
  have hd : Measurable d := actual_stationary_density_continuous.measurable.ennreal_ofReal
  have hC : 0 ≤ c := (criticalH_native_pos halfSpineType.val halfSpineType.property).le
  have hEL : E ⊆ Ico (0 : ℝ) Real.pi :=
    fun θ h => ⟨h.1, h.2.trans_lt (by linarith [Real.pi_pos])⟩
  have hLC : L = (Subtype.val : SpineType → ℝ) ⁻¹' E := by
    ext θ
    exact ⟨fun h => ⟨θ.property.1, h⟩, fun h => h.2⟩
  have hMain : actualStationaryStrictHalfCutMass =
      ∫⁻ θ : SpineType in L, g θ.val ∂SpineKernel.actualStationaryMeasure := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hL] with θ hθ
    exact actual_fullStep_halfCut_mass θ hθ
  have hMap : (∫⁻ θ : SpineType in L, g θ.val ∂SpineKernel.actualStationaryMeasure) =
      ∫⁻ θ in E, g θ ∂stationaryTypeMeasure := by
    rw [← lintegral_indicator hL, ← lintegral_indicator hE,
      ← SpineKernel.actualStationaryMeasure_map,
      lintegral_map (hg.indicator hE) measurable_subtype_coe]
    apply lintegral_congr
    intro θ
    rw [hLC]
    by_cases h : θ.val ∈ E <;> simp [h]
  rw [hMain, hMap, ← actual_stationary_halfCut_bessel]
  have hProduct : (∫⁻ θ in E, g θ ∂stationaryTypeMeasure) =
      ∫⁻ θ in E, ENNReal.ofReal (G θ) ∂volume := by
    rw [← lintegral_indicator hE, stationaryTypeMeasure,
      lintegral_withDensity_eq_lintegral_mul _ hd (hg.indicator hE)]
    rw [← lintegral_indicator hE, ← lintegral_indicator measurableSet_Ico]
    apply lintegral_congr
    intro θ
    by_cases ht : θ ∈ E
    · rw [indicator_of_mem ht, indicator_of_mem (hEL ht), Pi.mul_apply, indicator_of_mem ht]
      change ENNReal.ofReal (stationaryTypeDensity θ) * ENNReal.ofReal (c / H θ) =
        ENNReal.ofReal (G θ)
      exact (ENNReal.ofReal_mul (actual_stationary_density_nonneg θ ⟨ht.1, (hEL ht).2.le⟩)).symm
    · by_cases h : θ ∈ Ico (0 : ℝ) Real.pi <;> simp [ht, h, Pi.mul_apply]
  rw [hProduct]
  have hNonneg : 0 ≤ᵐ[volume.restrict E] G := by
    filter_upwards [ae_restrict_mem hE] with θ hθ
    have hH := criticalH_native_pos θ (hEL hθ)
    exact mul_nonneg (actual_stationary_density_nonneg θ ⟨hθ.1, (hEL hθ).2.le⟩)
      (div_nonneg hC hH.le)
  have hCont : ContinuousOn G E := actual_stationary_density_continuous.continuousOn.mul
    (continuousOn_const.div actual_H_continuous.continuousOn
      (fun θ hθ => (criticalH_native_pos θ (hEL hθ)).ne'))
  have hInt : IntegrableOn G E := hCont.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hNonneg,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ _)]

/-- The actual stationary mass for the literal angular cut rule. -/
theorem actualStationaryLiteralHalfCutMass_eq :
    (∫⁻ θ : SpineType in {θ | θ.val ≤ Real.pi / 2},
      spineStepMeasure θ.val {s | Real.pi / 2 ≤ finiteType s + continuationType s}
        ∂SpineKernel.actualStationaryMeasure) =
      ENNReal.ofReal ((J0 (WP.firstJ₀Zero / 2)) ^ 2 / |Real.cos WP.firstJ₀Zero|) := by
  rw [← actualStationaryStrictHalfCutMass_eq]
  apply lintegral_congr_ae
  have hM : MeasurableSet {θ : SpineType | θ.val ≤ Real.pi / 2} :=
    measurableSet_le measurable_subtype_coe measurable_const
  filter_upwards [ae_restrict_mem hM] with θ hθ
  rw [actual_fullStep_literalHalfCut_mass θ hθ, actual_fullStep_halfCut_mass θ hθ]

end WP.V5.Brownian.BC
