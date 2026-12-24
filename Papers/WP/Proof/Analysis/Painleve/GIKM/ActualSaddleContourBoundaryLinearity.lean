import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourBoundaryOperators

/-! Difference identities for the literal whole-saddle boundary operator. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory PainleveCauchyActual
open scoped ENNReal

local notation "RealLineL2" => Lp ℂ 2 (volume : Measure ℝ)

/-- The literal normalized remainder respects differences of L² densities. -/
theorem saddleCauchyRemainderL2_sub {a : ℝ} (ha : 0 < a) (f g : RealLineL2) :
    saddleCauchyRemainderL2 ha (f - g) =
      saddleCauchyRemainderL2 ha f - saddleCauchyRemainderL2 ha g := by
  let K := curvedCauchyRemainder (saddleContour a) (saddleContourDeriv a)
  have hInt (v : RealLineL2) : ∀ᵐ x ∂volume, Integrable (fun s => K (x, s) * v s) volume :=
    (saddleContour_cauchy_remainder_memLp ha (Lp.stronglyMeasurable v).measurable (Lp.memLp v)).1
  apply Lp.ext
  filter_upwards [saddleCauchyRemainderL2_ae ha (f - g),
    saddleCauchyRemainderL2_ae ha f,
    saddleCauchyRemainderL2_ae ha g, Lp.coeFn_sub (saddleCauchyRemainderL2 ha f)
      (saddleCauchyRemainderL2 ha g), hInt f, hInt g] with x hSub hF hG hDiff hFi hGi
  rw [hSub, hDiff, Pi.sub_apply, hF, hG, ← mul_sub]
  congr 1
  change (∫ s, K (x, s) * (f - g) s) = (∫ s, K (x, s) * f s) - ∫ s, K (x, s) * g s
  rw [← integral_sub hFi hGi]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f g] with s hs
  rw [hs, Pi.sub_apply, mul_sub]

theorem lowerSaddleCauchyBoundary_sub {a : ℝ} (ha : 0 < a) (f g : RealLineL2) :
    lowerSaddleCauchyBoundary ha (f - g) =
      lowerSaddleCauchyBoundary ha f - lowerSaddleCauchyBoundary ha g := by
  rw [lowerSaddleCauchyBoundary, lowerSaddleCauchyBoundary, lowerSaddleCauchyBoundary,
    lowerCauchyProjection_sub, saddleCauchyRemainderL2_sub]
  abel

end WP.Analysis.PainleveKapaevSaddleActual
