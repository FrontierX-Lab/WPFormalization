import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedAnalyticCauchy

/-! Literal physical circle traces of the mixed Cauchy integral. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open AddCircle Filter MeasureTheory PainleveCauchyActual
open scoped Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- The oriented matching-circle term with the original angular measure. -/
def kapaevMixedCircleCauchy (a ρ : ℝ) (f : KapaevMixedDensity) (z : ℂ) : ℂ :=
  offContourCauchyIntegral haarAddCircle (kapaevMatchingCircle a (a * ρ))
    (fun θ => (((a * ρ : ℝ) : ℂ) * fourier 1 θ) * f.1.1 θ) z

theorem kapaevMixedCircleCauchy_inside_trace {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) :
    Tendsto (fun r => insideCircleCauchyAtRadius r f.1.1) (𝓝[<] (1 : ℝ))
      (𝓝 (insideCircleCauchyProjection f.1.1)) ∧
    ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      (insideCircleCauchyAtRadius r f.1.1 : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle]
        fun θ => kapaevMixedCircleCauchy a ρ f (kapaevMatchingCircle a (a * ρ * r) θ) := by
  refine ⟨(tendsto_insideCircleCauchyAtRadius f.1.1).mono_left nhdsWithin_le_nhds, ?_⟩
  intro r hr₀ hr₁
  refine (insideCircleCauchyAtRadius_ae_eq_integral hr₀ hr₁ f.1.1).mono fun θ hθ => ?_
  change (insideCircleCauchyAtRadius r f.1.1) θ =
    kapaevMixedCircleCauchy a ρ f (kapaevMatchingCircle a (a * ρ * r) θ)
  rw [hθ, kapaevMixedCircleCauchy, offContourCauchyIntegral]
  apply integral_congr_ae
  apply ae_of_all
  intro η
  change insideCircleKernel r θ η * f.1.1 η = _
  rw [insideCircleKernel_eq_physical_fraction (-2 * (a : ℂ))
    (mul_pos h.positiveScale h.positiveRadius)]
  simp only [kapaevMatchingCircle, circleCauchyPoint, add_sub_cancel_left, div_mul_eq_mul_div]

theorem kapaevMixedCircleCauchy_outside_trace {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) :
    Tendsto (fun r => outsideCircleCauchyAtInverseRadius r f.1.1) (𝓝[<] (1 : ℝ))
      (𝓝 (outsideCircleCauchyProjection f.1.1)) ∧
    ∀ {r : ℝ}, 0 < r → r < 1 →
      (outsideCircleCauchyAtInverseRadius r f.1.1 : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle]
        fun θ => kapaevMixedCircleCauchy a ρ f (kapaevMatchingCircle a (a * ρ / r) θ) := by
  refine ⟨(tendsto_outsideCircleCauchyAtInverseRadius f.1.1).mono_left nhdsWithin_le_nhds, ?_⟩
  intro r hr₀ hr₁
  refine (outsideCircleCauchyAtInverseRadius_ae_eq_integral hr₀ hr₁ f.1.1).mono fun θ hθ => ?_
  change (outsideCircleCauchyAtInverseRadius r f.1.1) θ =
    kapaevMixedCircleCauchy a ρ f (kapaevMatchingCircle a (a * ρ / r) θ)
  rw [hθ, kapaevMixedCircleCauchy, offContourCauchyIntegral]
  apply integral_congr_ae
  apply ae_of_all
  intro η
  change outsideCircleKernel r θ η * f.1.1 η = _
  rw [outsideCircleKernel_eq_physical_fraction (-2 * (a : ℂ))
    (mul_pos h.positiveScale h.positiveRadius)]
  simp only [kapaevMatchingCircle, circleCauchyPoint, add_sub_cancel_left, div_mul_eq_mul_div]

end WP.Analysis.PainleveKapaevSaddleActual
