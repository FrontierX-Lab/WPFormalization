import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveTailSaddleOperators
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedAnalyticCauchy

/-! The exact integral on the original positive segment at the saddle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open MeasureTheory Set Filter PainleveCauchyActual

private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

/-- Integrating a zero-extended segment keeps its original finite parameter measure. -/
theorem integral_mul_extendPositiveTail (ρ : ℝ) (K : ℝ → ℂ) (f : KapaevPositiveAiryTailL2 ρ) :
    (∫ s, K s * extendPositiveTail ρ f s ∂rayMeasure) =
      ∫ s, K s * f s ∂kapaevPositiveAiryTailMeasure ρ := by
  calc
    _ = ∫ s, (Ioo (0 : ℝ) (3 - ρ)).indicator (fun t => K t * f t) s ∂rayMeasure := by
      apply integral_congr_ae
      filter_upwards [extendPositiveTail_ae ρ f] with s hs
      rw [hs]
      by_cases hS : s ∈ Ioo (0 : ℝ) (3 - ρ)
      · simp only [indicator_of_mem hS]
      · simp only [indicator_of_notMem hS, mul_zero]
    _ = ∫ s, K s * f s ∂(rayMeasure.restrict (Ioo 0 (3 - ρ))) :=
      integral_indicator measurableSet_Ioo
    _ = _ := by
      rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr
        (show Ioo (0 : ℝ) (3 - ρ) ⊆ Ioi 0 from fun _ hx => hx.1)]

/-- The integral from the literal positive Airy segment to a point of the physical saddle. -/
def kapaevPositiveTailToSaddleIntegral (a ρ : ℝ) (f : KapaevPositiveAiryTailL2 ρ) (q : ℝ) : ℂ :=
  ∫ s, ((a : ℂ) * kapaevPositiveAiryTailHalfPhase a ρ s /
    (kapaevPositiveAiryTailPoint a ρ s - saddleContour a q)) * f s ∂kapaevPositiveAiryTailMeasure ρ

theorem kapaevPositiveTailSaddleHalfOperator_literal_ae {a ρ ε : ℝ}
    (h : KapaevMixedContourScale a ρ) (he : |ε| = 1) (f : KapaevPositiveAiryTailL2 ρ) :
    (kapaevPositiveTailSaddleHalfOperator h he
        (extendPositiveTail ρ (reversePositiveTail ρ f)) : ℝ → ℂ) =ᵐ[rayMeasure]
      fun q => kapaevPositiveTailToSaddleIntegral a ρ f (ε * q) := by
  filter_upwards [kapaevPositiveTailSaddleHalfOperator_ae h he
    (extendPositiveTail ρ (reversePositiveTail ρ f))] with q hq
  rw [hq, integral_mul_extendPositiveTail ρ _ (reversePositiveTail ρ f)]
  let K (s : ℝ) := ((a : ℂ) * kapaevPositiveAiryTailHalfPhase a ρ s /
    (kapaevPositiveAiryTailPoint a ρ s - saddleContour a (ε * q))) * f s
  change _ = ∫ s, K s ∂kapaevPositiveAiryTailMeasure ρ
  rw [← (measurePreserving_positiveTailEndpointReflection ρ).integral_comp' K]
  apply integral_congr_ae
  filter_upwards [reversePositiveTail_ae ρ f, ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioo (a := 0) (b := 3 - ρ))] with t ht hT
  rw [kapaevPositiveTailToSaddleKernel, ite_eq_left hT, ht, positiveTailEndpointReflection_apply]

private abbrev saddleNegativeMeasure : Measure ℝ := volume.restrict (Iio 0)

private lemma measurePreserving_saddleNegativeToPositive :
    MeasurePreserving (fun x : ℝ => -x) saddleNegativeMeasure rayMeasure := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (s := Ioi (0 : ℝ)) measurableSet_Ioi
  have hPre : (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_Iio, Left.neg_pos_iff]
  rw [hPre] at h
  exact h

private lemma saddle_param_measure_split : rayMeasure + saddleNegativeMeasure = volume := by
  have hU : Ioi (0 : ℝ) ∪ Iio 0 = ({0} : Set ℝ)ᶜ := by
    ext x
    exact ⟨fun h => h.elim (fun hx => ne_of_gt hx) (fun hx => ne_of_lt hx),
      fun h => (lt_or_gt_of_ne h).elim Or.inr Or.inl⟩
  rw [← Measure.restrict_union (show Disjoint (Ioi (0 : ℝ)) (Iio 0) from
    disjoint_left.mpr fun x hx hy =>
      (not_lt_of_ge (le_of_lt (show 0 < x from hx))) (show x < 0 from hy)) measurableSet_Iio,
    hU, restrict_compl_singleton]

/-- Both signs of the original saddle parameter give the same literal segment integral. -/
theorem kapaevPositiveTailSaddleOperator_literal_ae {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevPositiveAiryTailL2 ρ) :
    (kapaevPositiveTailSaddleOperator h f : ℝ → ℂ) =ᵐ[volume]
      kapaevPositiveTailToSaddleIntegral a ρ f := by
  let e := extendPositiveTail ρ (reversePositiveTail ρ f)
  let p := kapaevPositiveTailSaddleHalfOperator h (ε := 1) (by norm_num) e
  let n := kapaevPositiveTailSaddleHalfOperator h (ε := -1) (by norm_num) e
  let pn := extendSaddlePositive p
  let nn := extendSaddlePositive n
  have hh := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hReflect := (reverseSaddle_ae nn).trans
    (hh.quasiMeasurePreserving.ae_eq_comp (extendSaddlePositive_ae n))
  have hVal : ∀ᵐ q ∂(volume : Measure ℝ), kapaevPositiveTailSaddleOperator h f q =
      (Ioi 0).indicator p q + (Ioi 0).indicator n (-q) := by
    filter_upwards [Lp.coeFn_add pn (reverseSaddle nn), extendSaddlePositive_ae p, hReflect]
      with q hA hP hN
    change (pn + reverseSaddle nn) q = _
    change reverseSaddle nn q = (Ioi 0).indicator n (-q) at hN
    rw [hA, Pi.add_apply, hP, hN]
  have hPos := kapaevPositiveTailSaddleHalfOperator_literal_ae h (ε := 1) (by norm_num) f
  have hNeg := measurePreserving_saddleNegativeToPositive.quasiMeasurePreserving.ae_eq_comp
    (kapaevPositiveTailSaddleHalfOperator_literal_ae h (ε := -1) (by norm_num) f)
  have hBoth : ∀ᵐ q ∂(rayMeasure + saddleNegativeMeasure),
      kapaevPositiveTailSaddleOperator h f q = kapaevPositiveTailToSaddleIntegral a ρ f q := by
    apply ae_add_measure_iff.mpr
    constructor
    · filter_upwards [ae_mono Measure.restrict_le_self hVal, hPos,
        ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))]
        with q hv hp hq
      have hn : -q ∉ Ioi (0 : ℝ) := by
        change ¬0 < -q
        exact not_lt.mpr (neg_nonpos.mpr (show 0 < q from hq).le)
      change p q = kapaevPositiveTailToSaddleIntegral a ρ f (1 * q) at hp
      rw [hv, indicator_of_mem hq, indicator_of_notMem hn, add_zero, hp, one_mul]
    · filter_upwards [ae_mono Measure.restrict_le_self hVal, hNeg,
        ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Iio (a := (0 : ℝ)))]
        with q hv hn hq
      have hp : q ∉ Ioi (0 : ℝ) := by
        change ¬0 < q
        exact not_lt.mpr (show q < 0 from hq).le
      have hq' : -q ∈ Ioi (0 : ℝ) := by
        change 0 < -q
        exact neg_pos.mpr (show q < 0 from hq)
      change n (-q) = kapaevPositiveTailToSaddleIntegral a ρ f (-1 * -q) at hn
      rw [hv, indicator_of_notMem hp, indicator_of_mem hq', zero_add, hn, neg_one_mul, neg_neg]
  rw [saddle_param_measure_split] at hBoth
  exact hBoth

private lemma measurePreserving_saddlePositiveToNegative :
    MeasurePreserving (MeasurableEquiv.neg ℝ) rayMeasure saddleNegativeMeasure := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (s := Iio (0 : ℝ)) measurableSet_Iio
  have hPre : (fun x : ℝ => -x) ⁻¹' Iio 0 = Ioi 0 := by
    ext x
    change -x < 0 ↔ 0 < x
    exact Left.neg_neg_iff
  rw [hPre] at h
  exact h

private abbrev SaddleL2 : Type := Lp ℂ 2 (volume : Measure ℝ)

private def kapaevSaddleToPositiveTailIntegrand (a ρ : ℝ) (f : SaddleL2) (s q : ℝ) : ℂ :=
  ((saddleContourDeriv a q * kapaevSaddleHalfPhase a q) /
    (saddleContour a q - kapaevPositiveAiryTailPoint a ρ s)) * f q

private lemma integrable_kapaevSaddleToPositiveTailIntegrand {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : SaddleL2)
    {s : ℝ} (hs : s ∈ Ioo 0 (3 - ρ)) :
    Integrable (kapaevSaddleToPositiveTailIntegrand a ρ f s) := by
  let d := a / 2 * (3 - ρ - s)
  have hA := h.positiveScale
  have hd : 0 < d := mul_pos (by positivity : 0 < a / 2) (sub_pos.mpr hs.2)
  have hP := kapaevSaddleTangentHalfPhase_memLp h.large
  have hM : Measurable (kapaevSaddleToPositiveTailIntegrand a ρ f s) := by
    have hf := (Lp.stronglyMeasurable f).measurable
    have hC := (saddleContour_continuous a).measurable
    have hT := hP.aestronglyMeasurable
    have hD := (continuous_saddleContourDeriv a).measurable
    unfold kapaevSaddleToPositiveTailIntegrand kapaevSaddleHalfPhase
      WP.Analysis.PainleveKapaevSaddleActual.kapaevG
    fun_prop
  have hInt := ((hP.integrable_mul (Lp.memLp f)).norm).const_mul d⁻¹
  apply hInt.mono' hM.aestronglyMeasurable
  apply ae_of_all
  intro q
  have hD : d ≤ ‖saddleContour a q - kapaevPositiveAiryTailPoint a ρ s‖ := calc
    _ ≤ a / 2 * ((3 - ρ - s) + |q|) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)
    _ ≤ _ := kapaevPositiveAiryTailPoint_saddle_distance h.positiveScale s q
  unfold kapaevSaddleToPositiveTailIntegrand
  rw [norm_mul, norm_div, div_eq_mul_inv]
  calc
    _ ≤ (‖saddleContourDeriv a q * kapaevSaddleHalfPhase a q‖ * d⁻¹) * ‖f q‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (inv_anti₀ hd hD) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by
      change _ = d⁻¹ * ‖(saddleContourDeriv a q * kapaevSaddleHalfPhase a q) * f q‖
      simp only [norm_mul]
      ring

/-- The integral from the whole physical saddle to the positive Airy segment. -/
def kapaevSaddleToPositiveTailIntegral (a ρ : ℝ) (f : SaddleL2) (s : ℝ) : ℂ :=
  ∫ q, kapaevSaddleToPositiveTailIntegrand a ρ f s q

theorem kapaevSaddlePositiveTailOperator_literal_ae {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : SaddleL2) :
    (kapaevSaddlePositiveTailOperator h f : ℝ → ℂ) =ᵐ[kapaevPositiveAiryTailMeasure ρ]
      kapaevSaddleToPositiveTailIntegral a ρ f := by
  let p := kapaevSaddleHalfPositiveTailOperator h (ε := 1) (by norm_num)
    (restrictSaddlePositive f)
  let n := kapaevSaddleHalfPositiveTailOperator h (ε := -1) (by norm_num)
    (restrictSaddlePositive (reverseSaddle f))
  let g := restrictPositiveTail ρ (p + n)
  have hPos := kapaevSaddleHalfPositiveTailOperator_ae h (ε := 1) (by norm_num)
    (restrictSaddlePositive f)
  have hNeg := kapaevSaddleHalfPositiveTailOperator_ae h (ε := -1) (by norm_num)
    (restrictSaddlePositive (reverseSaddle f))
  have hRestrict : kapaevPositiveAiryTailMeasure ρ ≤ rayMeasure :=
    Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  have hF := restrictSaddlePositive_ae f
  have hG := (restrictSaddlePositive_ae (reverseSaddle f)).trans
    (ae_mono Measure.restrict_le_self (reverseSaddle_ae f))
  have hRows : ∀ᵐ t ∂kapaevPositiveAiryTailMeasure ρ, g t =
      (∫ q, kapaevSaddleToPositiveTailKernel a ρ 1 (t, q) * f q ∂rayMeasure) +
        (∫ q, kapaevSaddleToPositiveTailKernel a ρ (-1) (t, q) * f (-q) ∂rayMeasure) := by
    filter_upwards [restrictPositiveTail_ae ρ (p + n),
      ae_mono hRestrict (Lp.coeFn_add p n), ae_mono hRestrict hPos, ae_mono hRestrict hNeg]
      with t hg ha hp hn
    change g t = _ at hg
    rw [hg, ha, Pi.add_apply, hp, hn]
    congr 1
    · exact integral_congr_ae (hF.mono fun q hQ =>
        congrArg (kapaevSaddleToPositiveTailKernel a ρ 1 (t, q) * ·) hQ)
    · exact integral_congr_ae (hG.mono fun q hQ =>
        congrArg (kapaevSaddleToPositiveTailKernel a ρ (-1) (t, q) * ·) hQ)
  have hReflect := (measurePreserving_positiveTailEndpointReflection ρ).quasiMeasurePreserving.ae
    hRows
  filter_upwards [reversePositiveTail_ae ρ g, hReflect, ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioo (a := 0) (b := 3 - ρ))] with s hs hr hS
  change reversePositiveTail ρ g s = _
  rw [hs]
  rw [positiveTailEndpointReflection_apply] at hr
  rw [hr]
  have hT : 3 - ρ - s ∈ Ioo (0 : ℝ) (3 - ρ) :=
    ⟨sub_pos.mpr hS.2, sub_lt_self _ hS.1⟩
  have hx : 3 - ρ - (3 - ρ - s) = s := by ring
  simp only [kapaevSaddleToPositiveTailKernel, ite_eq_left hT, hx, one_mul, neg_one_mul]
  have hI := integrable_kapaevSaddleToPositiveTailIntegrand h f hS
  let F := kapaevSaddleToPositiveTailIntegrand a ρ f s
  change (∫ q, F q ∂rayMeasure) + (∫ q, F (-q) ∂rayMeasure) = ∫ q, F q
  calc
    _ = (∫ q, F q ∂rayMeasure) + (∫ q, F q ∂saddleNegativeMeasure) := by
      rw [← measurePreserving_saddlePositiveToNegative.integral_comp' F]
      rfl
    _ = ∫ q, F q ∂(rayMeasure + saddleNegativeMeasure) :=
      (integral_add_measure (hI.mono_measure Measure.restrict_le_self)
        (hI.mono_measure Measure.restrict_le_self)).symm
    _ = _ := by rw [saddle_param_measure_split]

end WP.Analysis.PainleveKapaevSaddleActual
