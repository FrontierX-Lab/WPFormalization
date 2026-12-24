import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourGlobalCauchy
import Papers.WP.Proof.Analysis.Painleve.GIKM.RealLineCauchyFourier

/-! Whole-line L² boundary operators in the original saddle parameter. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory PainleveCauchyActual
open scoped ENNReal

local notation "RealLineL2" => Lp ℂ 2 (volume : Measure ℝ)

private def saddleRemainderIntegral (a : ℝ) (f : RealLineL2) (x : ℝ) : ℂ :=
  ∫ s : ℝ, curvedCauchyRemainder (saddleContour a) (saddleContourDeriv a) (x, s) * f s

private lemma saddleRemainderIntegral_memLp {a : ℝ} (ha : 0 < a) (f : RealLineL2) :
    MemLp (saddleRemainderIntegral a f) 2 volume :=
  (saddleContour_cauchy_remainder_memLp ha (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).2.1

/-- The normalized whole-curve Cauchy remainder on the original real parameter. -/
def saddleCauchyRemainderL2 {a : ℝ} (ha : 0 < a) (f : RealLineL2) : RealLineL2 :=
  cauchyFactor⁻¹ • (saddleRemainderIntegral_memLp ha f).toLp (saddleRemainderIntegral a f)

/-- The `L²` remainder operator is represented by the original geometric integral. -/
theorem saddleCauchyRemainderL2_ae {a : ℝ} (ha : 0 < a) (f : RealLineL2) :
    (saddleCauchyRemainderL2 ha f : ℝ → ℂ) =ᵐ[volume]
      fun x => cauchyFactor⁻¹ * ∫ s : ℝ,
        curvedCauchyRemainder (saddleContour a) (saddleContourDeriv a) (x, s) * f s := by
  let D := (saddleRemainderIntegral_memLp ha f).toLp (saddleRemainderIntegral a f)
  filter_upwards [Lp.coeFn_smul cauchyFactor⁻¹ D,
    (saddleRemainderIntegral_memLp ha f).coeFn_toLp] with x h₁ h₂
  rw [show saddleCauchyRemainderL2 ha f x = (cauchyFactor⁻¹ • D) x from rfl,
    h₁, Pi.smul_apply, smul_eq_mul, show D x = saddleRemainderIntegral a f x from h₂]
  rfl

private lemma norm_cauchyFactor : ‖cauchyFactor‖ = 2 * Real.pi := by
  rw [cauchyFactor, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]

/-- The normalized global correction has a bound independent of the scale. -/
theorem norm_saddleCauchyRemainderL2_le {a : ℝ} (ha : 0 < a) (f : RealLineL2) :
    ‖saddleCauchyRemainderL2 ha f‖ ≤ (1600 / 3 : ℝ) * ‖f‖ := by
  rw [saddleCauchyRemainderL2, norm_smul, norm_inv, Lp.norm_toLp, Lp.norm_def f]
  let A : ℝ := 2 * (1600 / 3 : ℝ) * Real.pi
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hTop : ENNReal.ofReal A * eLpNorm f 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
  have hRaw : eLpNorm (saddleRemainderIntegral a f) 2 volume ≤
      ENNReal.ofReal A * eLpNorm f 2 volume :=
    (saddleContour_cauchy_remainder_memLp ha (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).2.2
  have hLe := ENNReal.toReal_mono hTop hRaw
  have hLe' : (eLpNorm (saddleRemainderIntegral a f) 2 volume).toReal ≤
      A * (eLpNorm f 2 volume).toReal := by
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA] at hLe
  refine (mul_le_mul_of_nonneg_left hLe' (inv_nonneg.mpr (norm_nonneg _))).trans_eq ?_
  rw [norm_cauchyFactor, ← mul_assoc]
  congr 1
  dsimp [A]
  field_simp [Real.pi_pos.ne']

/-- The full upper Cauchy boundary operator in the original saddle parameter. -/
def upperSaddleCauchyBoundary {a : ℝ} (ha : 0 < a) (f : RealLineL2) : RealLineL2 :=
  upperCauchyProjection f + saddleCauchyRemainderL2 ha f

/-- The full lower Cauchy boundary operator in the original saddle parameter. -/
def lowerSaddleCauchyBoundary {a : ℝ} (ha : 0 < a) (f : RealLineL2) : RealLineL2 :=
  lowerCauchyProjection f + saddleCauchyRemainderL2 ha f

/-- The common geometric correction cancels in the original oriented jump. -/
theorem upper_sub_lowerSaddleCauchyBoundary {a : ℝ} (ha : 0 < a) (f : RealLineL2) :
    upperSaddleCauchyBoundary ha f - lowerSaddleCauchyBoundary ha f = f := by
  rw [upperSaddleCauchyBoundary, lowerSaddleCauchyBoundary, add_sub_add_right_eq_sub,
    upper_sub_lowerCauchyProjection]

theorem norm_upperSaddleCauchyBoundary_le {a : ℝ} (ha : 0 < a) (f : RealLineL2) :
    ‖upperSaddleCauchyBoundary ha f‖ ≤ (1 + (1600 / 3 : ℝ)) * ‖f‖ := by
  rw [upperSaddleCauchyBoundary, add_mul, one_mul]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_upperCauchyProjection_le f) (norm_saddleCauchyRemainderL2_le ha f))

theorem norm_lowerSaddleCauchyBoundary_le {a : ℝ} (ha : 0 < a) (f : RealLineL2) :
    ‖lowerSaddleCauchyBoundary ha f‖ ≤ (1 + (1600 / 3 : ℝ)) * ‖f‖ := by
  rw [lowerSaddleCauchyBoundary, add_mul, one_mul]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_lowerCauchyProjection_le f) (norm_saddleCauchyRemainderL2_le ha f))

end WP.Analysis.PainleveKapaevSaddleActual
