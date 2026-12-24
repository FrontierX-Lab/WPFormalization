import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentBoundary
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveTailSaddleIntegral
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedCircleBoundary

/-! Literal positive-segment cross evaluations on the original physical contour. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Filter MeasureTheory Set PainleveCauchyActual

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle
private abbrev SaddleL2 : Type := Lp ℂ 2 (volume : Measure ℝ)

private lemma positiveTailCauchy_eq_integral_physicalDensity {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevPositiveAiryTailL2 ρ) (z : ℂ) :
    kapaevPositiveTailCauchy a ρ f z =
      cauchyFactor⁻¹ * ∫ s, ((a : ℂ) / (kapaevPositiveAiryTailPoint a ρ s - z)) *
        kapaevPositiveTailPhysicalDensity h f s ∂kapaevPositiveAiryTailMeasure ρ := by
  unfold kapaevPositiveTailCauchy offContourCauchyIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards [kapaevPositiveTailPhysicalDensity_ae h f] with s hs
  rw [hs]
  simp only [div_eq_mul_inv]
  ring

/-- At the circle, the positive segment contributes its analytic integral. -/
theorem kapaevPositiveTailCircleOperator_analytic_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevPositiveAiryTailL2 ρ) :
    let p := extendPositiveTail ρ (kapaevPositiveTailPhysicalDensity h f)
    (cauchyFactor⁻¹ • kapaevPositiveTailCircleOperator h.positiveScale h.positiveRadius p :
      CircleCauchyL2) =ᵐ[angularMeasure]
        fun θ => kapaevPositiveTailCauchy a ρ f (kapaevMatchingCircle a (a * ρ) θ) := by
  intro p
  let T := kapaevPositiveTailCircleOperator h.positiveScale h.positiveRadius
  filter_upwards [kapaevPositiveTailCircleOperator_ae h.positiveScale h.positiveRadius p,
    Lp.coeFn_smul cauchyFactor⁻¹ (T p)] with θ hθ hM
  change (cauchyFactor⁻¹ • T p : CircleCauchyL2) θ = _
  rw [hM, Pi.smul_apply, smul_eq_mul, hθ, positiveTailCauchy_eq_integral_physicalDensity h f,
    integral_mul_extendPositiveTail ρ _ (kapaevPositiveTailPhysicalDensity h f)]
  rfl

/-- At either left ray, the positive segment contributes its analytic integral. -/
theorem kapaevPositiveTailExteriorOperator_analytic_ae {a ε ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) (f : KapaevPositiveAiryTailL2 ρ) :
    let p := extendPositiveTail ρ (kapaevPositiveTailPhysicalDensity h f)
    (cauchyFactor⁻¹ • kapaevPositiveTailExteriorOperator h.positiveScale he h.positiveRadius p :
      CauchyHalfRayL2) =ᵐ[rayMeasure]
        fun s => kapaevPositiveTailCauchy a ρ f (kapaevAiryScaledLeftRay a ε (ρ + s)) := by
  intro p
  let T := kapaevPositiveTailExteriorOperator h.positiveScale he h.positiveRadius
  filter_upwards [kapaevPositiveTailExteriorOperator_ae h.positiveScale he h.positiveRadius p,
    Lp.coeFn_smul cauchyFactor⁻¹ (T p)] with s hs hM
  change (cauchyFactor⁻¹ • T p : CauchyHalfRayL2) s = _
  rw [hM, Pi.smul_apply, smul_eq_mul, hs, positiveTailCauchy_eq_integral_physicalDensity h f,
    integral_mul_extendPositiveTail ρ _ (kapaevPositiveTailPhysicalDensity h f)]
  rfl

/-- At both halves of the original saddle, the finite segment has its same analytic value. -/
theorem kapaevPositiveTailSaddleOperator_analytic_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevPositiveAiryTailL2 ρ) :
    (cauchyFactor⁻¹ • kapaevPositiveTailSaddleOperator h f : SaddleL2) =ᵐ[volume]
      fun q => kapaevPositiveTailCauchy a ρ f (saddleContour a q) := by
  let T := kapaevPositiveTailSaddleOperator h
  filter_upwards [kapaevPositiveTailSaddleOperator_literal_ae h f,
    Lp.coeFn_smul cauchyFactor⁻¹ (T f)] with q hq hM
  change (cauchyFactor⁻¹ • T f : SaddleL2) q = _
  rw [hM, Pi.smul_apply, smul_eq_mul, hq, kapaevPositiveTailToSaddleIntegral,
    kapaevPositiveTailCauchy, offContourCauchyIntegral]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro s
  change ((a : ℂ) * kapaevPositiveAiryTailHalfPhase a ρ s / _) * f s =
    ((a : ℂ) * (kapaevPositiveAiryTailHalfPhase a ρ s * f s)) / _
  simp only [div_eq_mul_inv]
  ring

/-- The circle contributes its actual analytic value on the original positive line. -/
theorem kapaevCirclePositiveTailOperator_analytic_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) :
    (restrictPositiveTail ρ (kapaevCirclePositiveTailOperator h.positiveScale h.positiveRadius
        f.1.1) : KapaevPositiveAiryTailL2 ρ) =ᵐ[kapaevPositiveAiryTailMeasure ρ]
      fun s => kapaevMixedCircleCauchy a ρ f (kapaevPositiveAiryTailPoint a ρ s) := by
  let p := kapaevCirclePositiveTailOperator h.positiveScale h.positiveRadius f.1.1
  have hM : kapaevPositiveAiryTailMeasure ρ ≤ rayMeasure :=
    Measure.restrict_mono (fun _ hs => hs.1) le_rfl
  filter_upwards [restrictPositiveTail_ae ρ p, ae_mono hM
    (kapaevCirclePositiveTailOperator_ae h.positiveScale h.positiveRadius f.1.1)] with s hs hK
  change (restrictPositiveTail ρ p) s = _
  rw [hs, hK, kapaevMixedCircleCauchy, offContourCauchyIntegral]
  apply integral_congr_ae
  exact ae_of_all _ fun θ => div_mul_eq_mul_div _ _ _

/-- The physical value from either left ray on the positive segment's own parameter. -/
theorem kapaevExteriorPositiveTailOperator_analytic_ae {a ε ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) {p f : CauchyHalfRayL2}
    (hp : (p : ℝ → ℂ) =ᵐ[rayMeasure] fun t => f t * kapaevExteriorHalfPhase a ε (ρ + t)) :
    (cauchyFactor⁻¹ • restrictPositiveTail ρ
        (kapaevExteriorPositiveTailOperator h.positiveScale he h.positiveRadius p) :
          KapaevPositiveAiryTailL2 ρ) =ᵐ[kapaevPositiveAiryTailMeasure ρ]
      fun s => kapaevMixedExteriorCauchy a ε ρ f (kapaevPositiveAiryTailPoint a ρ s) := by
  let p' := kapaevExteriorPositiveTailOperator h.positiveScale he h.positiveRadius p
  have hM : kapaevPositiveAiryTailMeasure ρ ≤ rayMeasure :=
    Measure.restrict_mono (fun _ hs => hs.1) le_rfl
  filter_upwards [Lp.coeFn_smul cauchyFactor⁻¹ (restrictPositiveTail ρ p'),
    restrictPositiveTail_ae ρ p', ae_mono hM
      (kapaevExteriorPositiveTailOperator_ae h.positiveScale he h.positiveRadius p)]
      with s hs hR hK
  change (cauchyFactor⁻¹ • restrictPositiveTail ρ p' : KapaevPositiveAiryTailL2 ρ) s = _
  rw [hs, Pi.smul_apply, smul_eq_mul, hR, hK, kapaevMixedExteriorCauchy, offContourCauchyIntegral]
  congr 1
  apply integral_congr_ae
  filter_upwards [hp] with t ht
  rw [ht, kapaevExteriorPositiveTailKernel]
  simp only [div_eq_mul_inv]
  ring

/-- The saddle's whole analytic term on the finite positive segment. -/
theorem kapaevSaddlePositiveTailOperator_analytic_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) :
    (cauchyFactor⁻¹ • kapaevSaddlePositiveTailOperator h f.2 :
      KapaevPositiveAiryTailL2 ρ) =ᵐ[kapaevPositiveAiryTailMeasure ρ]
      fun s => kapaevMixedSaddleCauchy a f (kapaevPositiveAiryTailPoint a ρ s) := by
  let T := kapaevSaddlePositiveTailOperator h
  filter_upwards [kapaevSaddlePositiveTailOperator_literal_ae h f.2,
    Lp.coeFn_smul cauchyFactor⁻¹ (T f.2)] with s hs hM
  change (cauchyFactor⁻¹ • T f.2 : KapaevPositiveAiryTailL2 ρ) s = _
  rw [hM, Pi.smul_apply, smul_eq_mul, hs, kapaevSaddleToPositiveTailIntegral,
    kapaevMixedSaddleCauchy, offContourCauchyIntegral]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro q
  change ((saddleContourDeriv a q * kapaevSaddleHalfPhase a q) / _) * f.2 q =
    ((saddleContourDeriv a q * kapaevSaddleHalfPhase a q) * f.2 q) / _
  simp only [div_eq_mul_inv]
  ring

end WP.Analysis.PainleveKapaevSaddleActual
