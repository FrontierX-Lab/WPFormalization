import Papers.WP.Proof.Analysis.Painleve.GIKM.ContourMatrixDensity
import Mathlib.MeasureTheory.Function.L2Space

/-! Square-integrable estimates for the oriented Cauchy coefficient. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open MeasureTheory Filter
open scoped ENNReal NNReal

/-- The literal contour integral of a product satisfies the L² Hölder bound. -/
theorem norm_integral_mul_contourLp_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f g : Lp ℂ 2 μ) : ‖∫ t, f t * g t ∂μ‖ ≤ ‖f‖ * ‖g‖ := by
  have hf : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using Lp.memLp f
  have hg : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using Lp.memLp g
  have hfg := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf hg
  have hN (p : Lp ℂ 2 μ) : ‖p‖ = (∫ t, ‖p t‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [Lp.norm_def, (Lp.memLp p).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    norm_num
    exact Real.rpow_nonneg (integral_nonneg (μ := μ) fun x : X => sq_nonneg ‖p x‖) (1 / 2)
  rw [hN f, hN g]
  exact (norm_integral_le_integral_norm _).trans (by simpa only [norm_mul] using hfg)

/-- The coefficient tested against an L² tangent has the common essential jump bound. -/
theorem norm_integral_mulContourDensity_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (g f w : Lp ℂ 2 μ) {q : ℝ≥0} (hw : ∀ᵐ x ∂μ, ‖w x‖ ≤ q) :
    ‖∫ t, g t * (f t * w t) ∂μ‖ ≤ ‖g‖ * ((q : ℝ) * ‖f‖) := by
  have hEq : (∫ t, g t * (f t * w t) ∂μ) = ∫ t, g t * mulContourDensity f w hw t ∂μ := by
    apply integral_congr_ae
    exact (mulContourDensity_ae f w hw).mono fun t ht => congrArg (g t * ·) ht.symm
  rw [hEq]
  exact (norm_integral_mul_contourLp_le g _).trans
    (mul_le_mul_of_nonneg_left (norm_mulContourDensity_le f w hw) (norm_nonneg _))

end WP.Analysis.PainleveCauchyActual
