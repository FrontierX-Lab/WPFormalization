import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentAnalyticCauchy
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevEntireRatioCoefficient

/-! The five oriented masses and the actual Lax ratio on the same spectral ray. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set PainleveSpectralConeActual PainleveKapaevActual
open scoped Topology

/-- The first Laurent coefficient with the original orientation on all five pieces. -/
def kapaevFiveComponentCauchyCoefficient (a ρ : ℝ) (f : KapaevFiveComponentDensity ρ) : ℂ :=
  kapaevMixedPhysicalCauchyCoefficient a ρ f.1 + kapaevPositiveTailCauchyCoefficient a ρ f.2

theorem tendsto_kapaevFiveComponentCauchy_direction_coefficient {a ρ θ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevFiveComponentDensity ρ)
    (hSPos : exp (I * ((2 * Real.pi / 5 : ℝ) : ℂ)) ≠ exp (I * (θ : ℂ)))
    (hSNeg : exp (I * ((-2 * Real.pi / 5 : ℝ) : ℂ)) ≠ exp (I * (θ : ℂ)))
    (hEPos : kapaevAiryLeftHalfDirection 1 ^ 2 ≠ exp (I * (θ : ℂ)))
    (hENeg : kapaevAiryLeftHalfDirection (-1) ^ 2 ≠ exp (I * (θ : ℂ))) :
    Tendsto (fun r : ℝ => spectralConeRay r θ * kapaevFiveComponentCauchy a ρ f (spectralConeRay r θ))
      atTop (𝓝 (kapaevFiveComponentCauchyCoefficient a ρ f)) := by
  let ζ (r : ℝ) := spectralConeRay r θ
  let L := map ζ atTop
  let : L.IsCountablyGenerated := inferInstanceAs ((map ζ atTop).IsCountablyGenerated)
  have hInf : Tendsto (fun z : ℂ => ‖z‖) L atTop := by
    unfold L
    rw [Filter.Tendsto, Filter.map_map]
    apply tendsto_id.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (spectralConeRay_norm hr θ).symm
  have hf := tendsto_kapaevMixedPhysicalCauchy_direction_coefficient h f.1 hSPos hSNeg hEPos hENeg
  have hg := (tendsto_kapaevPositiveTailCauchy_coefficient h f.2 hInf).comp
    (show Tendsto ζ atTop L from le_rfl)
  simpa only [kapaevFiveComponentCauchyCoefficient, kapaevFiveComponentCauchy, mul_add, ζ,
    Function.comp_def] using hf.add hg

private lemma spectralUnit_re (θ : ℝ) : (exp (I * (θ : ℂ))).re = Real.cos θ := by
  simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]

private lemma saddleUnit_ne_referenceUnit {θ : ℝ} (hθ : Real.cos θ = Real.cos (Real.pi / 5))
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    exp (I * ((ε * (2 * Real.pi / 5) : ℝ) : ℂ)) ≠ exp (I * (θ : ℂ)) := by
  have hπ := Real.pi_pos
  have hc := Real.strictAntiOn_cos
    (show Real.pi / 5 ∈ Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
    (show 2 * Real.pi / 5 ∈ Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
    (show Real.pi / 5 < 2 * Real.pi / 5 by linarith)
  intro h
  have hR := congrArg Complex.re h
  rw [spectralUnit_re, spectralUnit_re, hθ] at hR
  rcases hε with rfl | rfl
  · rw [one_mul] at hR
    exact (ne_of_lt hc) hR
  · rw [neg_one_mul, Real.cos_neg] at hR
    exact (ne_of_lt hc) hR

private lemma exteriorUnit_ne_referenceUnit {θ : ℝ} (hθ : Real.cos θ = Real.cos (Real.pi / 5))
    (ε : ℝ) (hε : ε ^ 2 = 1) :
    kapaevAiryLeftHalfDirection ε ^ 2 ≠ exp (I * (θ : ℂ)) := by
  intro h
  have hR := congrArg Complex.re h
  have hExterior := re_kapaevExteriorDisplacement (a := 1) (ε := ε) (r := 1)
    (by norm_num) hε (by norm_num)
  have hDisp : kapaevExteriorDisplacement 1 ε 1 = kapaevAiryLeftHalfDirection ε ^ 2 := by
    unfold kapaevExteriorDisplacement kapaevAiryScaledLeftRay
    norm_num
  rw [hDisp] at hExterior
  norm_num at hExterior
  rw [spectralUnit_re, hExterior, hθ] at hR
  have hc := Real.cos_pos_of_mem_Ioo (show Real.pi / 5 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  linarith only [hc, hR]

/-- Both original reference directions give the same oriented Cauchy coefficient. -/
theorem tendsto_kapaevFiveComponentCauchy_referenceCos_coefficient {a ρ θ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevFiveComponentDensity ρ)
    (hθ : Real.cos θ = Real.cos (Real.pi / 5)) :
    Tendsto (fun r : ℝ =>
      let lam := spectralConeRay r θ
      lam * kapaevFiveComponentCauchy a ρ f lam) atTop
      (𝓝 (kapaevFiveComponentCauchyCoefficient a ρ f)) := by
  have hPos := saddleUnit_ne_referenceUnit hθ 1 (Or.inl rfl)
  have hNeg := saddleUnit_ne_referenceUnit hθ (-1) (Or.inr rfl)
  refine tendsto_kapaevFiveComponentCauchy_direction_coefficient h f ?_ ?_
    (exteriorUnit_ne_referenceUnit hθ 1 (by norm_num)) (exteriorUnit_ne_referenceUnit hθ (-1) (by norm_num))
  · simpa only [one_mul] using hPos
  · have he : (-1 : ℝ) * (2 * Real.pi / 5) = -2 * Real.pi / 5 := by ring
    rw [he] at hNeg
    exact hNeg

/-- The original upper frame cone contains a ray where the full Cauchy coefficient exists. -/
theorem tendsto_kapaevFiveComponentCauchy_referenceRay_coefficient {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevFiveComponentDensity ρ) :
    Tendsto (fun r : ℝ =>
      let lam := spectralConeRay r (Real.pi / 5)
      lam * kapaevFiveComponentCauchy a ρ f lam) atTop
      (𝓝 (kapaevFiveComponentCauchyCoefficient a ρ f)) :=
  tendsto_kapaevFiveComponentCauchy_referenceCos_coefficient h f rfl

/-- An identification of the original diagonal ratio with the reconstruction fixes its coefficient. -/
theorem actualKapaevShearedEntireRatio_coefficient_of_reconstruction {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevFiveComponentDensity ρ) (k j : ℤ) {x : ℂ}
    (hk : x ∈ actualKapaevRegularSet k) (hj : x ∈ actualKapaevRegularSet j)
    (hFrame : ∀ᶠ r : ℝ in atTop,
      let lam := spectralConeRay r (Real.pi / 5)
      actualKapaevShearedEntireRatio k j x lam 0 0 = 1 + kapaevFiveComponentCauchy a ρ f lam) :
    ((actualKapaevY k x - actualKapaevY j x) - (actualKapaevH k x - actualKapaevH j x) ^ 2) / 2 =
      kapaevFiveComponentCauchyCoefficient a ρ f := by
  have hδ : 0 < Real.pi / 10 := by positivity [Real.pi_pos]
  have hδπ : Real.pi / 10 < Real.pi / 5 := by linarith only [Real.pi_pos]
  have hφ : Real.pi / 5 ∈ Icc (Real.pi / 10) (2 * Real.pi / 5 - Real.pi / 10) :=
    ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
  have hR := tendsto_actualKapaevShearedEntireRatio_diagonal k j hk hj hδ hδπ hφ
  have hC := tendsto_kapaevFiveComponentCauchy_referenceRay_coefficient h f
  apply tendsto_nhds_unique hR
  apply hC.congr'
  filter_upwards [hFrame] with r hr
  rw [hr, add_sub_cancel_left]

end WP.Analysis.PainleveKapaevSaddleActual
