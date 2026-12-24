import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedFiveComponentDensity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentAnalyticCauchy

/-! The straight Cauchy terms agree in physical and dimensionless coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex MeasureTheory Set PainleveCauchyActual PainleveKapaevActual

private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

theorem actualExteriorScaledChart_eq (a ρ : ℝ) (upper : Bool) (s : ℝ) :
    kapaevAiryScaledLeftRay a (if upper then 1 else -1) (ρ + s) =
      actualExteriorHolomorphicChart a upper (actualExteriorRadius a ρ s : ℂ) := by
  rw [actualExteriorHolomorphicChart_real, actualExteriorRadius_eq]
  cases upper
  · exact (kapaev_lowerPhysicalRay_eq_scaled a (ρ + s)).symm
  · exact (kapaev_upperPhysicalRay_eq_scaled a (ρ + s)).symm

private theorem actualExteriorScaledTangent_eq (a : ℝ) (upper : Bool) :
    (a : ℂ) * kapaevAiryLeftHalfDirection (if upper then 1 else -1) ^ 2 =
      (↑(a / 2) : ℂ) * actualExteriorDirection upper := by
  have h := congrArg₂ (· - ·) (actualExteriorScaledChart_eq a 0 upper 1)
    (actualExteriorScaledChart_eq a 0 upper 0)
  simp only [kapaevAiryScaledLeftRay, actualExteriorHolomorphicChart, actualExteriorRadius,
    zero_add, ofReal_one, ofReal_zero, one_mul, zero_mul, mul_zero, mul_one, zero_div, add_zero] at h
  linear_combination h

private theorem integral_affine_weight_cancel {b : ℝ} (hb : 0 < b) (c : ℝ) {T : Set ℝ}
    (hT : MeasurableSet T) {f : ℝ → ℂ} (hf : AEStronglyMeasurable f (volume.restrict T)) :
    (∫ s in (fun s => b * s + c) ⁻¹' T, (b : ℂ) * f (b * s + c)) = ∫ t in T, f t := by
  rw [integral_const_mul, integral_comp_restricted_affine hb c hT hf, Complex.real_smul]
  rw [← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hb.ne', ofReal_one, one_mul]

/-- The original exterior Cauchy term uses precisely the dimensionless weighted L² density. -/
theorem actualDividedExteriorCauchy_eq_factored {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    (upper : Bool) (i j : Fin 2) (z : ℂ) :
    let ε : ℝ := if upper then 1 else -1
    let f := (memLp_actualDividedScaledExteriorEntry h hx hZero upper i j).toLp _
    actualDividedExteriorCauchy a ρ x upper i j z = cauchyFactor⁻¹ *
      offContourCauchyIntegral rayMeasure (fun s => kapaevAiryScaledLeftRay a ε (ρ + s))
        (fun s => ((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) *
          (kapaevExteriorHalfPhase a ε (ρ + s) * f s)) z := by
  dsimp only
  have hb : 0 < a / 2 := by have := h.positiveScale; positivity
  have hr : 0 < a * ρ / 2 := by have := h.positiveScale; have := h.positiveRadius; positivity
  let G (t : ℝ) := actualExteriorDirection upper * actualExteriorAdditiveEntry a x upper i j t /
      (actualExteriorHolomorphicChart a upper (t : ℂ) - z)
  have hAdd := actual_divided_exterior_jump_integrableOn h.positiveScale hr hx hZero upper i j
  change Integrable (actualExteriorAdditiveEntry a x upper i j)
    (volume.restrict (Ici (a * ρ / 2))) at hAdd
  rw [← restrict_Ioi_eq_restrict_Ici] at hAdd
  have hChart : Measurable (fun t : ℝ => actualExteriorHolomorphicChart a upper (t : ℂ) - z) := by
    unfold actualExteriorHolomorphicChart
    fun_prop
  have hInv : Measurable (fun t : ℝ => (actualExteriorHolomorphicChart a upper (t : ℂ) - z)⁻¹) := by
    simp only [← one_div]
    exact (measurable_const (a := (1 : ℂ))).div hChart
  have hm : AEStronglyMeasurable G (volume.restrict (Ioi (a * ρ / 2))) := by
    simpa only [G, div_eq_mul_inv, Pi.mul_def] using
      (hAdd.aestronglyMeasurable.const_mul (actualExteriorDirection upper)).mul
        hInv.aestronglyMeasurable
  have hAffine := integral_affine_weight_cancel hb (a * ρ / 2) measurableSet_Ioi hm
  change (∫ s in actualExteriorRadius a ρ ⁻¹' Ioi (a * ρ / 2),
    (↑(a / 2) : ℂ) * G (actualExteriorRadius a ρ s)) = _ at hAffine
  rw [preimage_actualExteriorRadius_Ioi h.positiveScale] at hAffine
  unfold actualDividedExteriorCauchy offContourCauchyIntegral
  change cauchyFactor⁻¹ * (∫ t in Ici (a * ρ / 2), G t) = _
  rw [← restrict_Ioi_eq_restrict_Ici, ← hAffine]
  congr 1
  apply integral_congr_ae
  filter_upwards [(memLp_actualDividedScaledExteriorEntry h hx hZero upper i j).coeFn_toLp] with s hs
  rw [hs, actualDividedScaledExteriorEntry_restore, actualExteriorScaledChart_eq,
    actualExteriorScaledTangent_eq]
  simp only [G, mul_div_assoc]
  ring

private theorem preimage_positiveRadius_Ioo {a : ℝ} (ha : 0 < a) (ρ : ℝ) :
    (fun s => a * s + (a * ρ - 2 * a)) ⁻¹' Ioo (a * ρ - 2 * a) a = Ioo 0 (3 - ρ) := by
  ext s
  change (a * ρ - 2 * a < a * s + (a * ρ - 2 * a) ∧ a * s + (a * ρ - 2 * a) < a) ↔
    (0 < s ∧ s < 3 - ρ)
  have hs : s < 3 - ρ ↔ a * s < a * (3 - ρ) := (mul_lt_mul_iff_right₀ ha).symm
  rw [lt_add_iff_pos_left, mul_pos_iff_of_pos_left ha, hs]
  constructor <;> intro h <;> exact ⟨h.1, by nlinarith only [h.2]⟩

/-- The original finite positive Cauchy integral has the same endpoints and line element. -/
theorem actualDividedPositiveSegmentCauchy_eq_factored {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (i j : Fin 2) (z : ℂ) :
    actualDividedPositiveSegmentCauchy a ρ x i j z =
      kapaevPositiveTailCauchy a ρ ((memLp_actualDividedPositiveFactoredEntry h hx i j).toLp _) z := by
  let T := Ioo (a * ρ - 2 * a) a
  let f (t : ℝ) := actualDividedSaddleBranch a x (-1) (t : ℂ) i j -
      actualDividedSaddleBranch a x 2 (t : ℂ) i j
  let g (t : ℝ) := f t / ((t : ℂ) - z)
  have hBranch (k : ℤ) : ContinuousOn (fun t : ℝ =>
      actualDividedSaddleBranch a x k (t : ℂ) i j) T := by
    intro t ht
    have hLeft : a * ρ - 2 * a < t := ht.1
    have hPos := mul_pos h.positiveScale h.positiveRadius
    have hSlit : (t : ℂ) + 2 * (a : ℂ) ∈ slitPlane := by
      left
      simp only [add_re, ofReal_re, mul_re, re_ofNat, im_ofNat, ofReal_im, mul_zero, sub_zero]
      linarith only [hLeft, hPos]
    have hA := analyticAt_pi_iff.mp
      (analyticAt_pi_iff.mp (actualDividedSaddleBranch_analyticAt hx k hSlit) i) j
    exact (hA.continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
  have hf : AEStronglyMeasurable f (volume.restrict T) :=
    (((hBranch (-1)).sub (hBranch 2)).locallyIntegrableOn measurableSet_Ioo).aestronglyMeasurable
  have hDenom : Measurable (fun t : ℝ => (t : ℂ) - z) := by fun_prop
  have hInv : Measurable (fun t : ℝ => ((t : ℂ) - z)⁻¹) := by
    simp only [← one_div]
    exact (measurable_const (a := (1 : ℂ))).div hDenom
  have hG : AEStronglyMeasurable g (volume.restrict T) := by
    simpa only [g, div_eq_mul_inv, Pi.mul_def] using hf.mul hInv.aestronglyMeasurable
  have hAffine := integral_affine_weight_cancel h.positiveScale (a * ρ - 2 * a)
    measurableSet_Ioo (show AEStronglyMeasurable g (volume.restrict (Ioo (a * ρ - 2 * a) a)) from hG)
  rw [preimage_positiveRadius_Ioo h.positiveScale] at hAffine
  unfold actualDividedPositiveSegmentCauchy kapaevPositiveTailCauchy offContourCauchyIntegral
  change cauchyFactor⁻¹ * (∫ t in Icc (a * ρ - 2 * a) a, g t) = _
  rw [← restrict_Ioo_eq_restrict_Icc, ← hAffine]
  congr 1
  apply integral_congr_ae
  filter_upwards [(memLp_actualDividedPositiveFactoredEntry h hx i j).coeFn_toLp] with s hs
  rw [hs, actualDividedPositiveFactoredEntry_restore]
  have hPoint : (↑(a * s + (a * ρ - 2 * a)) : ℂ) = kapaevPositiveAiryTailPoint a ρ s := by
    unfold kapaevPositiveAiryTailPoint
    congr 1
    ring
  simp only [g, f, hPoint, mul_div_assoc]

end WP.Analysis.PainleveKapaevSaddleActual
