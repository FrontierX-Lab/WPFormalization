import Papers.WP.Proof.Probability.OriginalWienerPositiveBridgeKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The exact density of the physical minimum of the ordinary positive
scalar bridge between its two observed positive endpoint heights. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

private abbrev W := standardWienerPathLaw.toMeasure

/-- Minimum over the complete compact physical lifetime of the scalar path. -/
def compactWienerMinimum (T : ℝ≥0) (g : C(Iic T,ℝ)) : ℝ := sInf (Set.range g)

theorem le_compactWienerMinimum (T : ℝ≥0) (g : C(Iic T,ℝ)) (z : ℝ) :
    z ≤ compactWienerMinimum T g ↔ ∀ t : Iic T, z ≤ g t := by
  let _ : CompactSpace (Iic T) := compact_wienerTime T
  let _ : Nonempty (Iic T) := ⟨⟨0,mem_Iic.mpr zero_le⟩⟩
  have hB : BddBelow (range g) := (isCompact_range g.continuous).bddBelow
  unfold compactWienerMinimum
  exact ⟨fun h t => h.trans (csInf_le hB (mem_range_self t)),
    fun h => le_csInf (range_nonempty _) (by rintro _ ⟨t,rfl⟩; exact h t)⟩

theorem measurable_compactWienerMinimum (T : ℝ≥0) : Measurable (compactWienerMinimum T) := by
  apply measurable_of_Ici
  intro z
  have h : compactWienerMinimum T ⁻¹' Ici z =
      ⋂ t : Iic T, {g : C(Iic T,ℝ) | z ≤ g t} := by
    ext g
    simp [le_compactWienerMinimum]
  rw [h]
  exact (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)).measurableSet

/-- The attachment-weight antiderivative evaluated at the physical
minimum threshold. -/
def positiveBridgeMinimumAntiderivative (T : ℝ≥0) (x y z : ℝ) : ℝ :=
  Real.exp (-2*(x-z)*(y-z)/(T:ℝ))

/-- The unnormalized finite middle minimum density with respect to
ordinary Lebesgue height. -/
def positiveBridgeMinimumRawDensity (T : ℝ≥0) (x y z : ℝ) : ℝ :=
  2*(x+y-2*z)/(T:ℝ) * positiveBridgeMinimumAntiderivative T x y z

private theorem hasDerivAt_positiveBridgeMinimum (T : ℝ≥0) (x y z : ℝ) :
    HasDerivAt (positiveBridgeMinimumAntiderivative T x y)
      (positiveBridgeMinimumRawDensity T x y z) z := by
  have hx : HasDerivAt (fun c : ℝ => x-c) (-1) z := (hasDerivAt_id z).const_sub x
  have hy : HasDerivAt (fun c : ℝ => y-c) (-1) z := (hasDerivAt_id z).const_sub y
  have hArg : HasDerivAt (fun c : ℝ => -2*(x-c)*(y-c)/(T:ℝ))
      (2*(x+y-2*z)/(T:ℝ)) z := by
    convert ((hx.mul hy).const_mul (-2)).div_const (T:ℝ) using 1
    · funext c
      simp only [Pi.mul_apply]
      ring
    · ring
  unfold positiveBridgeMinimumRawDensity positiveBridgeMinimumAntiderivative
  convert hArg.exp using 1 <;> ring

private theorem positiveBridgeMinimumAntiderivative_min (T : ℝ≥0) (x y : ℝ) :
    positiveBridgeMinimumAntiderivative T x y (min x y) = 1 := by
  rcases le_total x y with h | h
  · simp [positiveBridgeMinimumAntiderivative,min_eq_left h]
  · simp [positiveBridgeMinimumAntiderivative,min_eq_right h]

private theorem positiveBridgeMeasure_tail (T : ℝ≥0) (hT : 0 < T) (x y z : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 ≤ z) (hzm : z ≤ min x y) :
    ((originalPositiveBridgeKernel T (x,y)).map (compactWienerMinimum T)) (Ici z) =
      (ENNReal.ofReal (1-positiveBridgeMinimumAntiderivative T x y 0))⁻¹ *
        ENNReal.ofReal (1-positiveBridgeMinimumAntiderivative T x y z) := by
  let ν := W.map (wienerCompactBridge T)
  let A := bridgeAboveZero T x y
  let H (g : C(Iic T,ℝ)) := attachScalarBridgeEndpoints T x (y,g)
  have hH : Measurable H :=
    (measurable_attachScalarBridgeEndpoints T x).comp measurable_prodMk_left
  change (((ProbabilityTheory.cond ν A).map H).map (compactWienerMinimum T)) (Ici z) = _
  rw [Measure.map_map (measurable_compactWienerMinimum T) hH,
    Measure.map_apply ((measurable_compactWienerMinimum T).comp hH) measurableSet_Ici]
  have hPre : (compactWienerMinimum T ∘ H) ⁻¹' Ici z =
      {g | ∀ t : Iic T, z ≤ x+((t.val:ℝ)/(T:ℝ))*(y-x)+g t} := by
    ext g
    exact le_compactWienerMinimum T (H g) z
  rw [hPre]
  simpa only [positiveBridgeMinimumAntiderivative,sub_zero] using
    wienerCompactBridge_positive_survival_above T hT x y z hx hy hz (hzm.trans (min_le_left _ _)) |>.2

private def positiveBridgeMinimumDensityMeasure (T : ℝ≥0) (x y : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (1-positiveBridgeMinimumAntiderivative T x y 0))⁻¹ •
    (volume.restrict (Ioo 0 (min x y))).withDensity
      (fun z => ENNReal.ofReal (positiveBridgeMinimumRawDensity T x y z))

private theorem positiveBridgeDensityMeasure_tail (T : ℝ≥0) (hT : 0 < T) (x y z : ℝ)
    (hz : 0 ≤ z) (hzm : z ≤ min x y) :
    positiveBridgeMinimumDensityMeasure T x y (Ici z) =
      (ENNReal.ofReal (1-positiveBridgeMinimumAntiderivative T x y 0))⁻¹ *
        ENNReal.ofReal (1-positiveBridgeMinimumAntiderivative T x y z) := by
  let m := min x y
  let f := positiveBridgeMinimumRawDensity T x y
  have hf : Continuous f := by unfold f positiveBridgeMinimumRawDensity positiveBridgeMinimumAntiderivative; fun_prop
  have hInt : IntervalIntegrable f volume z m := hf.intervalIntegrable z m
  have hNon : 0 ≤ᵐ[volume.restrict (Ioc z m)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := z) (b := m))] with a ha
    have hax : a ≤ x := ha.2.trans (min_le_left _ _)
    have hay : a ≤ y := ha.2.trans (min_le_right _ _)
    have hs : 0 ≤ x+y-2*a := by linarith only [hax,hay]
    unfold f positiveBridgeMinimumRawDensity positiveBridgeMinimumAntiderivative
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hs) T.prop) (Real.exp_pos _).le
  have hInter : Ici z ∩ Icc 0 m = Icc z m := by
    ext a
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hz.trans h.1,h.2⟩⟩
  unfold positiveBridgeMinimumDensityMeasure
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume)),
    withDensity_apply _ measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  change _ * (∫⁻ a in Ici z ∩ Icc 0 m, ENNReal.ofReal (f a)) = _
  rw [hInter,← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume)),
    ← ofReal_integral_eq_lintegral_ofReal hInt.1 hNon,← intervalIntegral.integral_of_le hzm,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hasDerivAt_positiveBridgeMinimum T x y a) hInt,
    positiveBridgeMinimumAntiderivative_min]

private theorem positiveBridgeDensityMeasure_univ (T : ℝ≥0) (x y : ℝ) :
    positiveBridgeMinimumDensityMeasure T x y univ = positiveBridgeMinimumDensityMeasure T x y (Ici 0) := by
  unfold positiveBridgeMinimumDensityMeasure
  rw [Measure.smul_apply,Measure.smul_apply,withDensity_apply _ MeasurableSet.univ,
    withDensity_apply _ measurableSet_Ici,Measure.restrict_univ,Measure.restrict_restrict measurableSet_Ici,
    Set.inter_eq_right.mpr (fun _ ha => ha.1.le)]

/-- Exact continuous-height law of the compact physical minimum on the
actual scalar positive bridge. -/
theorem originalPositiveBridgeKernel_minimum_law (T : ℝ≥0) (hT : 0 < T)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (originalPositiveBridgeKernel T (x,y)).map (compactWienerMinimum T) =
      (ENNReal.ofReal (1-positiveBridgeMinimumAntiderivative T x y 0))⁻¹ •
        (volume.restrict (Ioo 0 (min x y))).withDensity
          (fun z => ENNReal.ofReal (positiveBridgeMinimumRawDensity T x y z)) := by
  let μ := (originalPositiveBridgeKernel T (x,y)).map (compactWienerMinimum T)
  let ν := positiveBridgeMinimumDensityMeasure T x y
  let m := min x y
  let c := ENNReal.ofReal (1-positiveBridgeMinimumAntiderivative T x y 0)
  have hm : 0 < m := lt_min hx hy
  have hc : 0 < c := by
    apply ENNReal.ofReal_pos.mpr
    unfold positiveBridgeMinimumAntiderivative
    rw [sub_zero,sub_zero]
    apply sub_pos.mpr
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hx) hy) (by exact_mod_cast hT))
  have hcTop : c ≠ ∞ := ENNReal.ofReal_ne_top
  let _ : IsProbabilityMeasure (originalPositiveBridgeKernel T (x,y)) :=
    originalPositiveBridgeKernel_isProbabilityMeasure T hT x y hx hy
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_compactWienerMinimum T).aemeasurable).2 inferInstance
  change μ = ν
  apply Measure.ext_of_Ici μ ν
  intro a
  have hIn (z : ℝ) (hz : 0 ≤ z) (hzm : z ≤ m) : μ (Ici z) = ν (Ici z) :=
    (positiveBridgeMeasure_tail T hT x y z hx hy hz hzm).trans
      (positiveBridgeDensityMeasure_tail T hT x y z hz hzm).symm
  have h0 : μ (Ici 0) = 1 := by
    unfold μ
    rw [positiveBridgeMeasure_tail T hT x y 0 hx hy le_rfl hm.le]
    exact ENNReal.inv_mul_cancel hc.ne' hcTop
  have hm0 : μ (Ici m) = 0 := by
    unfold μ
    rw [positiveBridgeMeasure_tail T hT x y m hx hy hm.le le_rfl]
    change c⁻¹ * ENNReal.ofReal (1-positiveBridgeMinimumAntiderivative T x y (min x y)) = 0
    rw [positiveBridgeMinimumAntiderivative_min,sub_self,ENNReal.ofReal_zero,mul_zero]
  rcases le_or_gt a 0 with ha | ha
  · have hμ : μ (Ici a) = 1 :=
      le_antisymm (by rw [← measure_univ (μ := μ)]; exact measure_mono (subset_univ _))
        (h0.symm.trans_le (measure_mono (Ici_subset_Ici.mpr ha)))
    have hν0 : ν (Ici 0) = 1 := (hIn 0 le_rfl hm.le).symm.trans h0
    have hν : ν (Ici a) = 1 := le_antisymm
      ((measure_mono (subset_univ _)).trans_eq ((positiveBridgeDensityMeasure_univ T x y).trans hν0))
      (hν0.symm.trans_le (measure_mono (Ici_subset_Ici.mpr ha)))
    rw [hμ,hν]
  · rcases le_or_gt a m with ham | ham
    · exact hIn a ha.le ham
    · have hνm : ν (Ici m) = 0 := (hIn m hm.le le_rfl).symm.trans hm0
      have hμa : μ (Ici a) = 0 := le_antisymm
        ((measure_mono (Ici_subset_Ici.mpr ham.le)).trans_eq hm0) bot_le
      have hνa : ν (Ici a) = 0 := le_antisymm
        ((measure_mono (Ici_subset_Ici.mpr ham.le)).trans_eq hνm) bot_le
      rw [hμa,hνa]


/-- The exact probability of exceeding a prescribed nonnegative gap
minimum threshold, with zero outside the observable height range. -/
def positiveBridgeMinimumAboveWeight (T : ℝ≥0) (x y H : ℝ) : ℝ≥0∞ :=
  if H ≤ min x y then
    (ENNReal.ofReal (1-positiveBridgeMinimumAntiderivative T x y 0))⁻¹ *
      ENNReal.ofReal (1-positiveBridgeMinimumAntiderivative T x y H)
  else 0

/-- Strict threshold survival of the actual positive bridge minimum.
The minimum law is atomless, so the closed and open thresholds agree. -/
theorem originalPositiveBridgeKernel_minimum_strictTail (T : ℝ≥0) (hT : 0 < T)
    (x y H : ℝ) (hx : 0 < x) (hy : 0 < y) (hH : 0 ≤ H) :
    ((originalPositiveBridgeKernel T (x,y)).map (compactWienerMinimum T)) (Ioi H) =
      positiveBridgeMinimumAboveWeight T x y H := by
  let μ := (originalPositiveBridgeKernel T (x,y)).map (compactWienerMinimum T)
  have hAC : μ ≪ volume := by
    unfold μ
    rw [originalPositiveBridgeKernel_minimum_law T hT x y hx hy]
    exact Measure.smul_absolutelyContinuous.trans
      ((withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous)
  change μ (Ioi H) = _
  rw [measure_congr (hAC.ae_le (Ioi_ae_eq_Ici (μ := volume))),positiveBridgeMinimumAboveWeight]
  split_ifs with h
  · exact positiveBridgeMeasure_tail T hT x y H hx hy hH h
  · have hm : μ (Ici (min x y)) = 0 := by
      unfold μ
      rw [positiveBridgeMeasure_tail T hT x y _ hx hy (le_min hx.le hy.le) le_rfl,
        positiveBridgeMinimumAntiderivative_min,sub_self,ENNReal.ofReal_zero,mul_zero]
    exact le_antisymm ((measure_mono (Ici_subset_Ici.mpr (le_of_not_ge h))).trans_eq hm) bot_le

/-- The ordinary scalar Wiener bridge between the two physical levels, without conditioning
on survival. -/
def ordinaryScalarBridgeMeasure (T : ℝ≥0) (x y : ℝ) : Measure (C(Iic T, ℝ)) :=
  (W.map (wienerCompactBridge T)).map (fun g => attachScalarBridgeEndpoints T x (y, g))

private theorem ordinaryScalarBridgeMinimum_tail_of_le (T : ℝ≥0) (hT : 0 < T)
    (x y z : ℝ) (hzx : z ≤ x) :
    ((ordinaryScalarBridgeMeasure T x y).map (compactWienerMinimum T)) (Ici z) =
      ENNReal.ofReal (1 - positiveBridgeMinimumAntiderivative T x y z) := by
  let H (g : C(Iic T, ℝ)) := attachScalarBridgeEndpoints T x (y, g)
  have hH : Measurable H :=
    (measurable_attachScalarBridgeEndpoints T x).comp measurable_prodMk_left
  unfold ordinaryScalarBridgeMeasure
  rw [Measure.map_map (measurable_compactWienerMinimum T) hH,
    Measure.map_apply ((measurable_compactWienerMinimum T).comp hH) measurableSet_Ici]
  have hPre : (compactWienerMinimum T ∘ H) ⁻¹' Ici z =
      {g | ∀ t : Iic T, z ≤ x + ((t.val : ℝ) / (T : ℝ)) * (y - x) + g t} := by
    ext g
    exact le_compactWienerMinimum T (H g) z
  rw [hPre]
  exact wienerCompactBridge_survival_above T hT x y z hzx

/-- The actual minimum of an unconditioned scalar bridge has the exact Gaussian-reflection
threshold law for every barrier. -/
theorem ordinaryScalarBridgeMinimum_tail (T : ℝ≥0) (hT : 0 < T) (x y z : ℝ) :
    ((ordinaryScalarBridgeMeasure T x y).map (compactWienerMinimum T)) (Ici z) =
      if z ≤ min x y then ENNReal.ofReal (1 - positiveBridgeMinimumAntiderivative T x y z)
      else 0 := by
  split
  · rename_i hz
    exact ordinaryScalarBridgeMinimum_tail_of_le T hT x y z (hz.trans (min_le_left _ _))
  · rename_i hz
    have hZero := ordinaryScalarBridgeMinimum_tail_of_le T hT x y (min x y) (min_le_left _ _)
    rw [positiveBridgeMinimumAntiderivative_min, sub_self, ENNReal.ofReal_zero] at hZero
    exact le_antisymm ((measure_mono (Ici_subset_Ici.2 (le_of_not_ge hz))).trans_eq hZero) bot_le

private theorem ordinaryMinimumDensity_tail (T : ℝ≥0) (x y z : ℝ) :
    ((volume.restrict (Iio (min x y))).withDensity
      (fun a => ENNReal.ofReal (positiveBridgeMinimumRawDensity T x y a))) (Ici z) =
      if z ≤ min x y then ENNReal.ofReal (1 - positiveBridgeMinimumAntiderivative T x y z)
      else 0 := by
  let m := min x y
  let f := positiveBridgeMinimumRawDensity T x y
  have hf : Continuous f := by
    unfold f positiveBridgeMinimumRawDensity positiveBridgeMinimumAntiderivative
    fun_prop
  rw [withDensity_apply _ measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hInter : Ici z ∩ Iio m = Ico z m := rfl
  change (∫⁻ a in Ici z ∩ Iio m, ENNReal.ofReal (f a)) = _
  rw [hInter]
  split
  · rename_i hz
    have hInt : IntervalIntegrable f volume z m := hf.intervalIntegrable z m
    have hNon : 0 ≤ᵐ[volume.restrict (Ioc z m)] f := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := z) (b := m))]
        with a ha
      have hax : a ≤ x := ha.2.trans (min_le_left _ _)
      have hay : a ≤ y := ha.2.trans (min_le_right _ _)
      have hs : 0 ≤ x + y - 2 * a := by linarith
      unfold f positiveBridgeMinimumRawDensity positiveBridgeMinimumAntiderivative
      exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hs) T.prop) (Real.exp_pos _).le
    rw [Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := volume)),
      ← ofReal_integral_eq_lintegral_ofReal hInt.1 hNon, ← intervalIntegral.integral_of_le hz,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun a _ => hasDerivAt_positiveBridgeMinimum T x y a) hInt,
      positiveBridgeMinimumAntiderivative_min]
  · rename_i hz
    rw [Ico_eq_empty (not_lt_of_ge (le_of_not_ge hz)), Measure.restrict_empty,
      lintegral_zero_measure]

/-- Exact continuous minimum density of the original ordinary bridge, with the original
Gaussian-reflection density on the entire physical half-line below both endpoints. -/
theorem ordinaryScalarBridgeMinimum_law (T : ℝ≥0) (hT : 0 < T) (x y : ℝ) :
    (ordinaryScalarBridgeMeasure T x y).map (compactWienerMinimum T) =
      (volume.restrict (Iio (min x y))).withDensity
        (fun a => ENNReal.ofReal (positiveBridgeMinimumRawDensity T x y a)) := by
  let : IsFiniteMeasure (ordinaryScalarBridgeMeasure T x y) := by
    unfold ordinaryScalarBridgeMeasure
    infer_instance
  apply Measure.ext_of_Ici
  intro z
  rw [ordinaryScalarBridgeMinimum_tail T hT x y z, ordinaryMinimumDensity_tail]

end WP.Probability.Wiener
