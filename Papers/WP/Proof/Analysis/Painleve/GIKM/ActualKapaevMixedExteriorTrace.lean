import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedAnalyticCauchy

/-! The literal positive and negative boundary traces on either original exterior ray. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set MeasureTheory PainleveCauchyActual
open scoped Topology NNReal

private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

private def exteriorPhysicalDensity {a ε ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) (f : CauchyHalfRayL2) : CauchyHalfRayL2 :=
  mulContourDensity (q := 1) f
    (kapaevExteriorHalfPhaseDensity h.large he h.positiveRadius h.physicalRadius)
    (by simpa only [NNReal.coe_one] using
      norm_kapaevExteriorHalfPhaseDensity_le_one h.large he h.positiveRadius h.physicalRadius)

private lemma exteriorPhysicalDensity_ae {a ε ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) (f : CauchyHalfRayL2) :
    (exteriorPhysicalDensity h he f : ℝ → ℂ) =ᵐ[rayMeasure]
      fun s => f s * kapaevExteriorHalfPhase a ε (ρ + s) := by
  filter_upwards [mulContourDensity_ae f
    (kapaevExteriorHalfPhaseDensity h.large he h.positiveRadius h.physicalRadius)
    (q := 1) (by simpa only [NNReal.coe_one] using
      norm_kapaevExteriorHalfPhaseDensity_le_one h.large he h.positiveRadius h.physicalRadius),
    kapaevExteriorHalfPhaseDensity_ae h.large he h.positiveRadius h.physicalRadius] with s hs hp
  unfold exteriorPhysicalDensity
  rw [hs, hp]

private lemma exteriorPhysicalDensity_integrable {a ε ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) (f : CauchyHalfRayL2) :
    Integrable (exteriorPhysicalDensity h he f : ℝ → ℂ) rayMeasure :=
  ((Lp.memLp f).integrable_mul
    (kapaevExteriorHalfPhase_memLp h.large he h.positiveRadius h.physicalRadius)).congr
    (exteriorPhysicalDensity_ae h he f).symm

/-- The original affinely extended ray parameter; upper and lower offsets
are taken in the direction of the same physical oriented tangent. -/
def kapaevExteriorAffinePoint (a ε ρ : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) * ((ρ + z) * kapaevAiryLeftHalfDirection ε ^ 2 - 2)

/-- The exterior-ray term with the physical line element and original half phase. -/
def kapaevMixedExteriorCauchy (a ε ρ : ℝ) (f : CauchyHalfRayL2) (z : ℂ) : ℂ :=
  cauchyFactor⁻¹ * offContourCauchyIntegral rayMeasure
    (fun s => kapaevAiryScaledLeftRay a ε (ρ + s))
    (fun s => ((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) *
      (kapaevExteriorHalfPhase a ε (ρ + s) * f s)) z

private lemma kapaevMixedExteriorCauchy_affine_eq {a ε ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (he : ε ^ 2 = 1) (f : CauchyHalfRayL2) (z : ℂ) :
    kapaevMixedExteriorCauchy a ε ρ f (kapaevExteriorAffinePoint a ε ρ z) =
      ∫ s, (exteriorPhysicalDensity h he f) s *
        (cauchyFactor * ((s : ℂ) - z))⁻¹ ∂rayMeasure := by
  rw [kapaevMixedExteriorCauchy, offContourCauchyIntegral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [exteriorPhysicalDensity_ae h he f] with s hs
  rw [hs]
  let d := (a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2
  let Δ := kapaevAiryScaledLeftRay a ε (ρ + s) - kapaevExteriorAffinePoint a ε ρ z
  change cauchyFactor⁻¹ * (d * (kapaevExteriorHalfPhase a ε (ρ + s) * f s) / Δ) =
    f s * kapaevExteriorHalfPhase a ε (ρ + s) * (cauchyFactor * ((s : ℂ) - z))⁻¹
  calc
    _ = f s * kapaevExteriorHalfPhase a ε (ρ + s) * (cauchyFactor⁻¹ * (d / Δ)) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [show d / Δ = ((s : ℂ) - z)⁻¹ from
        kapaev_exteriorRay_same_ray_kernel h.positiveScale he z, mul_inv]

private lemma integral_extendHalfRay_eq (p : CauchyHalfRayL2) (k : ℝ → ℂ) :
    (∫ s, (extendRestrictedLine measurableSet_Ioi p) s * k s) = ∫ s, p s * k s ∂rayMeasure := by
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [extendRestrictedLine_ae measurableSet_Ioi p] with s hs
  rw [hs]
  by_cases hm : s ∈ Ioi (0 : ℝ)
  · simp only [indicator_of_mem hm]
  · simp only [indicator_of_notMem hm, zero_mul]

/-- The exact orbit of the upper physical ray under a positive normal
offset, together with the strong trace on that ray. -/
theorem kapaevMixedExteriorCauchy_upper_trace {a ε ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) (f : CauchyHalfRayL2) :
    let p := exteriorPhysicalDensity h he f
    let e := extendRestrictedLine measurableSet_Ioi p
    Tendsto (fun y => restrictLine (Ioi 0) (upperCauchyAtHeight y e)) (𝓝[>] (0 : ℝ))
      (𝓝 (upperHalfRayCauchyProjection p)) ∧
    ∀ {y : ℝ}, 0 < y →
      (restrictLine (Ioi 0) (upperCauchyAtHeight y e) : ℝ → ℂ) =ᵐ[rayMeasure]
        fun x => kapaevMixedExteriorCauchy a ε ρ f
          (kapaevExteriorAffinePoint a ε ρ ((x : ℂ) + (y : ℂ) * I)) := by
  let p := exteriorPhysicalDensity h he f
  let e := extendRestrictedLine measurableSet_Ioi p
  have hEq : (e : ℝ → ℂ) =ᵐ[volume] (Ioi 0).indicator p :=
    extendRestrictedLine_ae measurableSet_Ioi p
  have hInt : Integrable (e : ℝ → ℂ) :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr
      (exteriorPhysicalDensity_integrable h he f)).congr hEq.symm
  refine ⟨(lipschitz_restrictLine (Ioi 0)).continuous.continuousAt.tendsto.comp
    ((upperCauchyAtHeight_tendsto e).mono_left nhdsWithin_le_nhds), ?_⟩
  intro y hy
  filter_upwards [restrictLine_ae (Ioi 0) (upperCauchyAtHeight y e),
    ae_mono Measure.restrict_le_self (upperCauchyAtHeight_ae_eq_integral_of_integrable e hInt hy)]
    with x h₁ h₂
  exact h₁.trans (h₂.trans ((integral_extendHalfRay_eq p _).trans
    (kapaevMixedExteriorCauchy_affine_eq h he f ((x : ℂ) + (y : ℂ) * I)).symm))

/-- The exact physical ray at a negative normal offset and its strong lower trace. -/
theorem kapaevMixedExteriorCauchy_lower_trace {a ε ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (he : ε ^ 2 = 1) (f : CauchyHalfRayL2) :
    let p := exteriorPhysicalDensity h he f
    let e := extendRestrictedLine measurableSet_Ioi p
    Tendsto (fun y => restrictLine (Ioi 0) (lowerCauchyAtDepth y e)) (𝓝[>] (0 : ℝ))
      (𝓝 (lowerHalfRayCauchyProjection p)) ∧
    ∀ {y : ℝ}, 0 < y →
      (restrictLine (Ioi 0) (lowerCauchyAtDepth y e) : ℝ → ℂ) =ᵐ[rayMeasure]
        fun x => kapaevMixedExteriorCauchy a ε ρ f
          (kapaevExteriorAffinePoint a ε ρ ((x : ℂ) - (y : ℂ) * I)) := by
  let p := exteriorPhysicalDensity h he f
  let e := extendRestrictedLine measurableSet_Ioi p
  have hEq : (e : ℝ → ℂ) =ᵐ[volume] (Ioi 0).indicator p :=
    extendRestrictedLine_ae measurableSet_Ioi p
  have hInt : Integrable (e : ℝ → ℂ) :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr
      (exteriorPhysicalDensity_integrable h he f)).congr hEq.symm
  refine ⟨(lipschitz_restrictLine (Ioi 0)).continuous.continuousAt.tendsto.comp
    ((lowerCauchyAtDepth_tendsto e).mono_left nhdsWithin_le_nhds), ?_⟩
  intro y hy
  filter_upwards [restrictLine_ae (Ioi 0) (lowerCauchyAtDepth y e),
    ae_mono Measure.restrict_le_self (lowerCauchyAtDepth_ae_eq_integral_of_integrable e hInt hy)]
    with x h₁ h₂
  exact h₁.trans (h₂.trans ((integral_extendHalfRay_eq p _).trans
    (kapaevMixedExteriorCauchy_affine_eq h he f ((x : ℂ) - (y : ℂ) * I)).symm))

end WP.Analysis.PainleveKapaevSaddleActual
