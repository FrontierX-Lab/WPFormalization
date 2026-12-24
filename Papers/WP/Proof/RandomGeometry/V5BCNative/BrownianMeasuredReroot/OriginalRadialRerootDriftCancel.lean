import Papers.WP.Proof.Probability.OriginalPinnedRadialPrefix
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialRerootGapDensity

/-! The endpoint factors of the actual positive radial bridge and each
successive radial transition cancel on a complete contour grid. -/

noncomputable section
set_option autoImplicit false

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.MeasuredReroot

open WP.Probability.Wiener

/-- The original entrance density equals the first contour-gap factor
times the observed positive height. -/
theorem radialEntranceDensity_eq_contourGapDensity (T : ℝ≥0) (y : ℝ) (hy : 0 < y) :
    ENNReal.ofReal (2 * y ^ 2 / (T : ℝ)) * gaussianPDF 0 T y =
      ENNReal.ofReal y * ENNReal.ofReal (contourGapDensity T y) := by
  rw [gaussianPDF, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * y ^ 2 / (T : ℝ)),
    ← ENNReal.ofReal_mul hy.le]
  unfold contourGapDensity
  congr 1
  ring

/-- Multiplying the terminal zero-pinning heat by the observed height
gives the final contour-gap factor with the same normalization. -/
theorem radialPinningHeat_mul_height_eq_contourGapDensity (T : ℝ≥0) (y : ℝ) (hy : 0 < y) :
    ENNReal.ofReal y * radialPinningHeat T y = ENNReal.ofReal (contourGapDensity T y) := by
  rw [radialPinningHeat, ← ENNReal.ofReal_mul hy.le]
  unfold contourGapDensity
  have hGaussian : gaussianPDFReal y T 0 = gaussianPDFReal 0 T y := by
    unfold gaussianPDFReal
    rw [zero_sub, sub_zero, neg_sq]
  rw [hGaussian]
  congr 1
  ring

/-- The positive-height Doob-transform factors telescope on every
finite ordered grid of the original radial path. -/
theorem radialHeightFactors_telescope {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : ∀ i, 0 < x i) :
    x 0 * (∏ i : Fin n, x i.succ / x i.castSucc) = x (Fin.last n) := by
  have hProd : x 0 * (∏ i : Fin n, x i.succ) =
      x (Fin.last n) * (∏ i : Fin n, x i.castSucc) := by
    rw [← Fin.prod_univ_succ x, Fin.prod_univ_castSucc x, mul_comm]
  have hDen : (∏ i : Fin n, x i.castSucc) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (hx i.castSucc).ne'
  rw [Finset.prod_div_distrib, ← mul_div_assoc, hProd, mul_div_cancel_right₀ _ hDen]

end WP.V5.Brownian.MeasuredReroot
