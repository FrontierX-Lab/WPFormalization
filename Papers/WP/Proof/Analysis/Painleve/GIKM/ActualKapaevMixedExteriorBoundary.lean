import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedCircleBoundary

/-! Exact off-component evaluation on the two original exterior rows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open AddCircle Filter MeasureTheory Set PainleveCauchyActual

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

private lemma circleExteriorKernel_eq_circle_term (a ε ρ : ℝ) (f : KapaevMixedDensity) (s : ℝ) :
    (∫ θ, kapaevCircleExteriorKernel a ε ρ s θ * f.1.1 θ ∂haarAddCircle) =
      kapaevMixedCircleCauchy a ρ f (kapaevAiryScaledLeftRay a ε (ρ + s)) := by
  unfold kapaevMixedCircleCauchy offContourCauchyIntegral
  apply integral_congr_ae
  apply ae_of_all
  intro θ
  change kapaevCircleExteriorKernel a ε ρ s θ * f.1.1 θ = _
  rw [kapaevCircleExteriorKernel, div_mul_eq_mul_div]

private lemma saddleExteriorKernel_eq_saddle_term (a ε ρ : ℝ) (f : KapaevMixedDensity) (s : ℝ) :
    cauchyFactor⁻¹ * contourKernelIntegral volume (kapaevSaddleExteriorHalfKernel a ε ρ) f.2 s =
      kapaevMixedSaddleCauchy a f (kapaevAiryScaledLeftRay a ε (ρ + s)) := by
  unfold kapaevMixedSaddleCauchy contourKernelIntegral offContourCauchyIntegral
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro q
  unfold kapaevSaddleExteriorHalfKernel
  simp only [div_eq_mul_inv]
  ring

private lemma exteriorRayCrossKernel_eq_exterior_term {a ε δ ρ : ℝ} {p f : CauchyHalfRayL2}
    (hp : (p : ℝ → ℂ) =ᵐ[rayMeasure] fun s => f s * kapaevExteriorHalfPhase a δ (ρ + s))
    (s : ℝ) :
    cauchyFactor⁻¹ * (∫ t, kapaevExteriorRayCrossKernel a ε δ ρ (s, t) * p t ∂rayMeasure) =
      kapaevMixedExteriorCauchy a δ ρ f (kapaevAiryScaledLeftRay a ε (ρ + s)) := by
  unfold kapaevMixedExteriorCauchy offContourCauchyIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards [hp] with t ht
  rw [ht, kapaevExteriorRayCrossKernel]
  simp only [div_eq_mul_inv]
  ring

private lemma exteriorBoundary_row_ae {a ε δ ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (hε : ε ^ 2 = 1) (hδ : δ ^ 2 = 1) (hDiff : ε ≠ δ)
    (f : KapaevMixedDensity) (own : CauchyHalfRayL2) {g other : CauchyHalfRayL2}
    (hg : (g : ℝ → ℂ) =ᵐ[rayMeasure] fun s => other s * kapaevExteriorHalfPhase a δ (ρ + s)) :
    let C := kapaevCircleExteriorOperator h.positiveScale hε h.positiveRadius f.1.1
    let R := kapaevExteriorRayCrossOperator h.positiveScale hε hδ hDiff h.positiveRadius.le g
    let S := kapaevSaddleExteriorHalfOperator h.large hε h.positiveRadius f.2
    (own + C + cauchyFactor⁻¹ • R + cauchyFactor⁻¹ • S : CauchyHalfRayL2) =ᵐ[rayMeasure]
      fun s => own s + kapaevMixedCircleCauchy a ρ f (kapaevAiryScaledLeftRay a ε (ρ + s)) +
        kapaevMixedExteriorCauchy a δ ρ other (kapaevAiryScaledLeftRay a ε (ρ + s)) +
        kapaevMixedSaddleCauchy a f (kapaevAiryScaledLeftRay a ε (ρ + s)) := by
  intro C R S
  let W : CauchyHalfRayL2 := own + C
  let RC : CauchyHalfRayL2 := cauchyFactor⁻¹ • R
  let SC : CauchyHalfRayL2 := cauchyFactor⁻¹ • S
  have hCircle := kapaevCircleExteriorOperator_ae h.positiveScale hε h.positiveRadius f.1.1
  have hOther := kapaevExteriorRayCrossOperator_ae h.positiveScale hε hδ hDiff h.positiveRadius.le g
  have hSaddle := kapaevSaddleExteriorHalfOperator_ae h.large hε h.positiveRadius f.2
  filter_upwards [Lp.coeFn_add (W + RC) SC, Lp.coeFn_add W RC, Lp.coeFn_add own C,
    Lp.coeFn_smul cauchyFactor⁻¹ R, Lp.coeFn_smul cauchyFactor⁻¹ S, hCircle, hOther, hSaddle]
    with s h1 h2 h3 h4 h5 hC hR hS
  change C s = _ at hC
  change R s = _ at hR
  change S s = _ at hS
  change (W + RC + SC) s = _
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, hC, hR, hS,
    circleExteriorKernel_eq_circle_term a ε ρ f,
    exteriorRayCrossKernel_eq_exterior_term hg, saddleExteriorKernel_eq_saddle_term a ε ρ f]

theorem kapaevMixedCauchyBoundary_exteriorPos_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (upper : Bool) (f : KapaevMixedDensity) :
    let p := (kapaevMixedPhysicalDensity h f).1.2.1
    let own := if upper then upperHalfRayCauchyProjection p else lowerHalfRayCauchyProjection p
    ((kapaevMixedCauchyBoundary h upper f).1.2.1 : ℝ → ℂ) =ᵐ[rayMeasure]
      fun s => own s + kapaevMixedCircleCauchy a ρ f (kapaevAiryScaledLeftRay a 1 (ρ + s)) +
        kapaevMixedExteriorCauchy a (-1) ρ f.1.2.2 (kapaevAiryScaledLeftRay a 1 (ρ + s)) +
        kapaevMixedSaddleCauchy a f (kapaevAiryScaledLeftRay a 1 (ρ + s)) := by
  intro p own
  exact exteriorBoundary_row_ae h (ε := 1) (δ := -1) (by norm_num) (by norm_num)
    (by norm_num) f own (kapaevMixedPhysicalDensity_rayNeg_ae h f)

theorem kapaevMixedCauchyBoundary_exteriorNeg_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (upper : Bool) (f : KapaevMixedDensity) :
    let p := (kapaevMixedPhysicalDensity h f).1.2.2
    let own := if upper then upperHalfRayCauchyProjection p else lowerHalfRayCauchyProjection p
    ((kapaevMixedCauchyBoundary h upper f).1.2.2 : ℝ → ℂ) =ᵐ[rayMeasure]
      fun s => own s + kapaevMixedCircleCauchy a ρ f (kapaevAiryScaledLeftRay a (-1) (ρ + s)) +
        kapaevMixedExteriorCauchy a 1 ρ f.1.2.1 (kapaevAiryScaledLeftRay a (-1) (ρ + s)) +
        kapaevMixedSaddleCauchy a f (kapaevAiryScaledLeftRay a (-1) (ρ + s)) := by
  intro p own
  exact exteriorBoundary_row_ae h (ε := -1) (δ := 1) (by norm_num) (by norm_num)
    (by norm_num) f own (kapaevMixedPhysicalDensity_rayPos_ae h f)

end WP.Analysis.PainleveKapaevSaddleActual
