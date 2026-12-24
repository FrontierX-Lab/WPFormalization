import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualFiveComponentContourReflection
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentDirectionalCoefficient

/-! The reflected original correction has exactly the conjugate original Laurent coefficient. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter PainleveSpectralConeActual
open scoped Topology ComplexConjugate

/-- Both coefficients are read on the original physical reference rays with their original spectral
normalization. -/
theorem kapaevFiveComponentCauchyCoefficient_reflect {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevFiveComponentDensity ρ) :
    kapaevFiveComponentCauchyCoefficient a ρ (kapaevFiveComponentReflectedDensity f) =
      conj (kapaevFiveComponentCauchyCoefficient a ρ f) := by
  let Z := fun r : ℝ => spectralConeRay r (Real.pi / 5)
  let W := fun r : ℝ => spectralConeRay r (-(Real.pi / 5))
  have hRay (r : ℝ) : W r = conj (Z r) := by
    simp only [W, Z, spectralConeRay, map_mul, conj_ofReal, ← exp_conj, conj_I,
      ofReal_neg, neg_mul, mul_neg]
  have hLimit := tendsto_kapaevFiveComponentCauchy_referenceCos_coefficient h f
    (Real.cos_neg (Real.pi / 5))
  have hReflect :
      Tendsto (fun r => Z r * kapaevFiveComponentCauchy a ρ (kapaevFiveComponentReflectedDensity f) (Z r))
        atTop (𝓝 (conj (kapaevFiveComponentCauchyCoefficient a ρ f))) := by
    have hConj := Complex.continuous_conj.continuousAt.tendsto.comp hLimit
    apply hConj.congr
    intro r
    change conj (W r * kapaevFiveComponentCauchy a ρ f (W r)) = _
    rw [map_mul, hRay, conj_conj, kapaevFiveComponentCauchy_reflect h f]
  exact tendsto_nhds_unique
    (tendsto_kapaevFiveComponentCauchy_referenceRay_coefficient h (kapaevFiveComponentReflectedDensity f))
    hReflect

end WP.Analysis.PainleveKapaevSaddleActual
