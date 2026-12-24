import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedAnalyticCauchy
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleModelNormalTraces

/-! Literal traces of the saddle term of the analytic mixed Cauchy integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory PainleveCauchyActual
open scoped Topology NNReal

theorem kapaevMixedPhysicalDensity_saddle_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) :
    ((kapaevMixedPhysicalDensity h f).2 : ℝ → ℂ) =ᵐ[volume]
      fun s => f.2 s * kapaevSaddleHalfPhase a s := by
  let p := kapaevSaddleHalfPhaseDensity h.positiveScale
  have hp : ∀ᵐ s ∂(volume : Measure ℝ), ‖p s‖ ≤ (1 : ℝ≥0) := by
    simpa only [NNReal.coe_one] using norm_kapaevSaddleHalfPhaseDensity_le_one h.positiveScale
  change (mulContourDensity f.2 p hp : ℝ → ℂ) =ᵐ[volume] _
  filter_upwards [mulContourDensity_ae f.2 p hp,
    kapaevSaddleHalfPhaseDensity_ae h.positiveScale] with s hs ht
  change p s = _ at ht
  rw [hs, ht]

lemma kapaevMixedPhysicalDensity_saddle_integrable {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevMixedDensity) :
    Integrable ((kapaevMixedPhysicalDensity h f).2 : ℝ → ℂ) :=
  ((Lp.memLp f.2).integrable_mul (kapaevSaddleHalfPhase_memLp h.positiveScale)).congr
    (kapaevMixedPhysicalDensity_saddle_ae h f).symm

/-- The saddle term of the mixed physical Cauchy integral with its original tangent. -/
def kapaevMixedSaddleCauchy (a : ℝ) (f : KapaevMixedDensity) (z : ℂ) : ℂ :=
  cauchyFactor⁻¹ * offContourCauchyIntegral volume (saddleContour a)
    (fun s => (saddleContourDeriv a s * kapaevSaddleHalfPhase a s) * f.2 s) z

private lemma kapaevMixedSaddleCauchy_normal_eq {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) (x y : ℝ) :
    kapaevMixedSaddleCauchy a f (saddleNormalPoint a x y) =
      ∫ s, curvedDisplacedKernel (saddleContour a) (saddleContourDeriv a) x y s *
        (kapaevMixedPhysicalDensity h f).2 s := by
  rw [kapaevMixedSaddleCauchy, offContourCauchyIntegral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [kapaevMixedPhysicalDensity_saddle_ae h f] with s hs
  rw [hs, curvedDisplacedKernel, saddleNormalPoint, mul_inv, div_eq_mul_inv,
    sub_add_eq_sub_sub]
  ring

theorem kapaevMixedSaddleCauchy_upper_trace {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) :
    let p := (kapaevMixedPhysicalDensity h f).2
    Tendsto (upperSaddleCauchyAtHeight h.positiveScale p) (𝓝[>] (0 : ℝ))
      (𝓝 (upperSaddleCauchyBoundary h.positiveScale p)) ∧
    ∀ {y : ℝ}, 0 < y → y ≤ 1 / 2000000 →
      (upperSaddleCauchyAtHeight h.positiveScale p y : ℝ → ℂ) =ᵐ[volume]
        fun x => kapaevMixedSaddleCauchy a f (saddleNormalPoint a x y) := by
  exact ⟨tendsto_upperSaddleCauchyAtHeight h.positiveScale _, fun hy hy' =>
    (upperSaddleCauchyAtHeight_ae_of_integrable h.positiveScale _
      (kapaevMixedPhysicalDensity_saddle_integrable h f) hy hy').mono fun x hx =>
        hx.trans (kapaevMixedSaddleCauchy_normal_eq h f x _).symm⟩

theorem kapaevMixedSaddleCauchy_lower_trace {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevMixedDensity) :
    let p := (kapaevMixedPhysicalDensity h f).2
    Tendsto (lowerSaddleCauchyAtDepth h.positiveScale p) (𝓝[>] (0 : ℝ))
      (𝓝 (lowerSaddleCauchyBoundary h.positiveScale p)) ∧
    ∀ {y : ℝ}, 0 < y → y ≤ 1 / 2000000 →
      (lowerSaddleCauchyAtDepth h.positiveScale p y : ℝ → ℂ) =ᵐ[volume]
        fun x => kapaevMixedSaddleCauchy a f (saddleNormalPoint a x (-y)) := by
  exact ⟨tendsto_lowerSaddleCauchyAtDepth h.positiveScale _, fun hy hy' =>
    (lowerSaddleCauchyAtDepth_ae_of_integrable h.positiveScale _
      (kapaevMixedPhysicalDensity_saddle_integrable h f) hy hy').mono fun x hx =>
        hx.trans (kapaevMixedSaddleCauchy_normal_eq h f x _).symm⟩

end WP.Analysis.PainleveKapaevSaddleActual
