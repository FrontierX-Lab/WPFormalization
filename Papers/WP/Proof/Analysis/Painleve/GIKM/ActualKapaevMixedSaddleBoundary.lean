import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedTraceComponents

/-! Exact off-component evaluation in the original saddle boundary row. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open AddCircle Filter MeasureTheory PainleveCauchyActual

private abbrev SaddleL2 := Lp ℂ 2 (volume : Measure ℝ)

private lemma kapaevCircleSaddleKernel_eq_circle_term (a ρ : ℝ) (f : KapaevMixedDensity) (x : ℝ) :
    contourKernelIntegral haarAddCircle (kapaevCircleSaddleKernel a (a * ρ)) f.1.1 x =
      kapaevMixedCircleCauchy a ρ f (saddleContour a x) := by
  unfold contourKernelIntegral kapaevMixedCircleCauchy offContourCauchyIntegral
  apply integral_congr_ae
  apply ae_of_all
  intro θ
  change ((((a * ρ : ℝ) : ℂ) * fourier 1 θ) /
      (kapaevMatchingCircle a (a * ρ) θ - saddleContour a x)) * f.1.1 θ = _
  rw [div_mul_eq_mul_div]

private lemma kapaevExteriorSaddleHalfKernel_eq_exterior_term (a ε ρ : ℝ)
    (f : CauchyHalfRayL2) (x : ℝ) :
    cauchyFactor⁻¹ * contourKernelIntegral (volume.restrict (Set.Ioi 0))
      (kapaevExteriorSaddleHalfKernel a ε ρ) f x =
      kapaevMixedExteriorCauchy a ε ρ f (saddleContour a x) := by
  unfold contourKernelIntegral kapaevMixedExteriorCauchy offContourCauchyIntegral
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro s
  unfold kapaevExteriorSaddleHalfKernel
  simp only [div_eq_mul_inv]
  ring

/-- In the saddle row the three off-component terms of the original
boundary operator equal the same analytic functions evaluated on the saddle. -/
theorem kapaevMixedCauchyBoundary_saddle_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (upper : Bool) (f : KapaevMixedDensity) :
    let p := (kapaevMixedPhysicalDensity h f).2
    let own := if upper then upperSaddleCauchyBoundary h.positiveScale p
      else lowerSaddleCauchyBoundary h.positiveScale p
    ((kapaevMixedCauchyBoundary h upper f).2 : ℝ → ℂ) =ᵐ[volume]
      fun x => own x + kapaevMixedCircleCauchy a ρ f (saddleContour a x) +
        kapaevMixedExteriorCauchy a 1 ρ f.1.2.1 (saddleContour a x) +
        kapaevMixedExteriorCauchy a (-1) ρ f.1.2.2 (saddleContour a x) := by
  intro p own
  have hR₀ : 0 ≤ a * ρ := mul_nonneg h.positiveScale.le h.positiveRadius.le
  have hR : a * ρ ≤ a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
  let C := kapaevCircleSaddleOperator h.positiveScale hR₀ hR f.1.1
  let Epos := kapaevExteriorSaddleHalfOperator h.positiveScale (ε := 1) (by norm_num)
    h.positiveRadius h.physicalRadius f.1.2.1
  let Eneg := kapaevExteriorSaddleHalfOperator h.positiveScale (ε := -1) (by norm_num)
    h.positiveRadius h.physicalRadius f.1.2.2
  let E : SaddleL2 := Epos + Eneg
  let EC : SaddleL2 := cauchyFactor⁻¹ • E
  have hRow : (kapaevMixedCauchyBoundary h upper f).2 = own + (C + EC) := rfl
  have hCircle := kapaevCircleSaddleOperator_ae h.positiveScale hR₀ hR f.1.1
  have hPositive := kapaevExteriorSaddleHalfOperator_ae h.positiveScale (ε := 1) (by norm_num)
    h.positiveRadius h.physicalRadius f.1.2.1
  have hNegative := kapaevExteriorSaddleHalfOperator_ae h.positiveScale (ε := -1) (by norm_num)
    h.positiveRadius h.physicalRadius f.1.2.2
  rw [hRow]
  filter_upwards [Lp.coeFn_add own (C + EC), Lp.coeFn_add C EC, Lp.coeFn_smul cauchyFactor⁻¹ E,
    Lp.coeFn_add Epos Eneg, hCircle, hPositive, hNegative] with x h1 h2 h3 h4 hC hPos hNeg
  change C x = _ at hC
  change Epos x = _ at hPos
  change Eneg x = _ at hNeg
  change (own + (C + EC)) x = _
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul]
  change own x + (C x + cauchyFactor⁻¹ * ((Epos + Eneg) x)) = _
  rw [h4, Pi.add_apply, hC, hPos, hNeg, mul_add,
    kapaevCircleSaddleKernel_eq_circle_term, kapaevExteriorSaddleHalfKernel_eq_exterior_term,
    kapaevExteriorSaddleHalfKernel_eq_exterior_term]
  ring

end WP.Analysis.PainleveKapaevSaddleActual
