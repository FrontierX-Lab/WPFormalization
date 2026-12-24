import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourShortArc
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCurvedArcCauchyAtOffset

/-! Actual bilateral Cauchy traces on short segments of the Kapaev saddle contour. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set
open PainleveCauchyActual
open scoped ENNReal Topology SchwartzMap

/-- The literal saddle contour admits the two original normal traces on every
short supported segment. The boundary difference equals the original density. -/
theorem exists_actual_saddle_contour_bilateral_cauchy {a : ℝ} (ha : 0 < a) (q : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : RegularCauchyArc (q - ρ) (q + ρ),
      A.parameter = saddleContour a ∧ A.derivative = saddleContourDeriv a ∧
        ∀ f : 𝓢(ℝ, ℂ), (∀ x ∉ Icc (q - ρ) (q + ρ), f x = 0) →
          ∃ U V : ℝ → RestrictedLineL2 (Icc (q - ρ) (q + ρ)),
            Tendsto U (𝓝[>] (0 : ℝ)) (𝓝 (upperCurvedArcCauchyProjection A (schwartzArcDensity f))) ∧
            Tendsto V (𝓝[>] (0 : ℝ)) (𝓝 (lowerCurvedArcCauchyProjection A (schwartzArcDensity f))) ∧
            (∀ y : ℝ, 0 < y →
              (U y : ℝ → ℂ) =ᵐ[volume.restrict (Icc (q - ρ) (q + ρ))]
                fun x : ℝ => ∫ s : ℝ in Icc (q - ρ) (q + ρ),
                  curvedDisplacedKernel (saddleContour a) (saddleContourDeriv a) x y s * f s) ∧
            (∀ y : ℝ, 0 < y →
              (V y : ℝ → ℂ) =ᵐ[volume.restrict (Icc (q - ρ) (q + ρ))]
                fun x : ℝ => ∫ s : ℝ in Icc (q - ρ) (q + ρ),
                  curvedDisplacedKernel (saddleContour a) (saddleContourDeriv a) x (-y) s * f s) ∧
            upperCurvedArcCauchyProjection A (schwartzArcDensity f) -
              lowerCurvedArcCauchyProjection A (schwartzArcDensity f) = schwartzArcDensity f := by
  obtain ⟨ρ, hρ, A, hA, hD, _, hSlope, hShort⟩ :=
    exists_saddleContour_short_regularCauchyArc ha q
  refine ⟨ρ, hρ, A, hA, hD, ?_⟩
  intro f hf
  refine ⟨supportedUpperCurvedArcAtHeight A hSlope hShort f,
    supportedLowerCurvedArcAtDepth A hSlope hShort f,
    tendsto_supportedUpperCurvedArcAtHeight A hSlope hShort f hf,
    tendsto_supportedLowerCurvedArcAtDepth A hSlope hShort f hf, ?_, ?_,
    upper_sub_lowerCurvedArcCauchyProjection A (schwartzArcDensity f)⟩
  · intro y hy
    simpa only [hA, hD] using supportedUpperCurvedArcAtHeight_ae A hSlope hShort f hf hy
  · intro y hy
    simpa only [hA, hD] using supportedLowerCurvedArcAtDepth_ae A hSlope hShort f hf hy

end WP.Analysis.PainleveKapaevSaddleActual
