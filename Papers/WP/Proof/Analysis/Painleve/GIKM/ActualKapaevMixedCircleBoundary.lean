import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedTraceComponents

/-! Exact off-component evaluation in the original matching-circle boundary row. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open AddCircle Filter MeasureTheory Set PainleveCauchyActual
open scoped NNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

private lemma kapaevExteriorPhaseProduct_ae {a ε ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) (f : CauchyHalfRayL2) :
    (mulContourDensity (q := 1) f
      (kapaevExteriorHalfPhaseDensity h.large he h.positiveRadius h.physicalRadius)
      (by simpa only [NNReal.coe_one] using
        norm_kapaevExteriorHalfPhaseDensity_le_one h.large he h.positiveRadius h.physicalRadius) :
      ℝ → ℂ) =ᵐ[rayMeasure] fun s => f s * kapaevExteriorHalfPhase a ε (ρ + s) := by
  filter_upwards [mulContourDensity_ae f
    (kapaevExteriorHalfPhaseDensity h.large he h.positiveRadius h.physicalRadius)
    (q := 1) (by simpa only [NNReal.coe_one] using
      norm_kapaevExteriorHalfPhaseDensity_le_one h.large he h.positiveRadius h.physicalRadius),
    kapaevExteriorHalfPhaseDensity_ae h.large he h.positiveRadius h.physicalRadius] with s hs hB
  rw [hs, hB]

lemma kapaevMixedPhysicalDensity_rayPos_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) :
    ((kapaevMixedPhysicalDensity h f).1.2.1 : ℝ → ℂ) =ᵐ[rayMeasure]
      fun s => f.1.2.1 s * kapaevExteriorHalfPhase a 1 (ρ + s) :=
  kapaevExteriorPhaseProduct_ae h (ε := 1) (by norm_num) f.1.2.1

lemma kapaevMixedPhysicalDensity_rayNeg_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) :
    ((kapaevMixedPhysicalDensity h f).1.2.2 : ℝ → ℂ) =ᵐ[rayMeasure]
      fun s => f.1.2.2 s * kapaevExteriorHalfPhase a (-1) (ρ + s) :=
  kapaevExteriorPhaseProduct_ae h (ε := -1) (by norm_num) f.1.2.2

private lemma exteriorCircleKernel_eq_exterior_term {a ε ρ : ℝ} {p f : CauchyHalfRayL2}
    (hp : (p : ℝ → ℂ) =ᵐ[rayMeasure] fun s => f s * kapaevExteriorHalfPhase a ε (ρ + s))
    (θ : AddCircle (1 : ℝ)) :
    cauchyFactor⁻¹ * (∫ s, kapaevExteriorCircleKernel a ε ρ θ s * p s ∂rayMeasure) =
      kapaevMixedExteriorCauchy a ε ρ f (kapaevMatchingCircle a (a * ρ) θ) := by
  unfold kapaevMixedExteriorCauchy offContourCauchyIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards [hp] with s hs
  rw [hs, kapaevExteriorCircleKernel]
  simp only [div_eq_mul_inv]
  ring

private lemma saddleCircleKernel_eq_saddle_term {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) (θ : AddCircle (1 : ℝ)) :
    cauchyFactor⁻¹ * contourKernelIntegral volume (kapaevSaddleCircleKernel a (a * ρ))
      (kapaevMixedPhysicalDensity h f).2 θ =
      kapaevMixedSaddleCauchy a f (kapaevMatchingCircle a (a * ρ) θ) := by
  unfold kapaevMixedSaddleCauchy offContourCauchyIntegral contourKernelIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards [kapaevMixedPhysicalDensity_saddle_ae h f] with s hs
  rw [hs, kapaevSaddleCircleKernel]
  simp only [div_eq_mul_inv]
  ring

/-- In the original circle row, all three off-component terms equal the
literal analytic contributions at the same angular point. -/
theorem kapaevMixedCauchyBoundary_circle_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (upper : Bool) (f : KapaevMixedDensity) :
    let own := if upper then insideCircleCauchyProjection f.1.1
      else outsideCircleCauchyProjection f.1.1
    ((kapaevMixedCauchyBoundary h upper f).1.1 : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle]
      fun θ => own θ + kapaevMixedExteriorCauchy a 1 ρ f.1.2.1 (kapaevMatchingCircle a (a * ρ) θ) +
        kapaevMixedExteriorCauchy a (-1) ρ f.1.2.2 (kapaevMatchingCircle a (a * ρ) θ) +
        kapaevMixedSaddleCauchy a f (kapaevMatchingCircle a (a * ρ) θ) := by
  intro own
  let g := kapaevMixedPhysicalDensity h f
  have hR₀ : 0 ≤ a * ρ := mul_nonneg h.positiveScale.le h.positiveRadius.le
  have hR : a * ρ ≤ a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le
  let Epos := kapaevExteriorCircleOperator h.positiveScale (ε := 1) (by norm_num)
    h.positiveRadius g.1.2.1
  let Eneg := kapaevExteriorCircleOperator h.positiveScale (ε := -1) (by norm_num)
    h.positiveRadius g.1.2.2
  let S := kapaevSaddleCircleOperator h.positiveScale hR₀ hR g.2
  let E : CircleCauchyL2 := Epos + Eneg
  let EC : CircleCauchyL2 := cauchyFactor⁻¹ • E
  let SC : CircleCauchyL2 := cauchyFactor⁻¹ • S
  have hRow : (kapaevMixedCauchyBoundary h upper f).1.1 = own + EC + SC := rfl
  have hPositive := kapaevExteriorCircleOperator_ae h.positiveScale (ε := 1)
    (by norm_num) h.positiveRadius g.1.2.1
  have hNegative := kapaevExteriorCircleOperator_ae h.positiveScale (ε := -1)
    (by norm_num) h.positiveRadius g.1.2.2
  have hSaddle := kapaevSaddleCircleOperator_ae h.positiveScale hR₀ hR g.2
  rw [hRow]
  filter_upwards [Lp.coeFn_add (own + EC) SC, Lp.coeFn_add own EC,
    Lp.coeFn_smul cauchyFactor⁻¹ E, Lp.coeFn_smul cauchyFactor⁻¹ S, Lp.coeFn_add Epos Eneg,
    hPositive, hNegative, hSaddle] with θ h1 h2 h3 h4 h5 hPos hNeg hS
  change Epos θ = _ at hPos
  change Eneg θ = _ at hNeg
  change S θ = _ at hS
  change (own + EC + SC) θ = _
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]
  change own θ + cauchyFactor⁻¹ * ((Epos + Eneg) θ) + cauchyFactor⁻¹ * S θ = _
  rw [h5, Pi.add_apply, hPos, hNeg, hS, mul_add,
    exteriorCircleKernel_eq_exterior_term (kapaevMixedPhysicalDensity_rayPos_ae h f),
    exteriorCircleKernel_eq_exterior_term (kapaevMixedPhysicalDensity_rayNeg_ae h f),
    saddleCircleKernel_eq_saddle_term h f]
  ring

end WP.Analysis.PainleveKapaevSaddleActual
