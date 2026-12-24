import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedExteriorUniformJacobian
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! The area density on an actual real developing chart is the genuine
hyperbolic volume of its image, by the original Haar normalization. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Set MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane

local notation "E₂" => ℝ × ℝ

/-- The hyperbolic `dx dy / y²` density in a real developing chart. -/
def actualWPClosedDevelopingAreaDensity
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : H × E₂ → E₂) (q : H × E₂) : ℝ :=
  |(actualWPClosedExteriorChartDerivative F q).det| / (F q).2 ^ 2

private theorem real_height_density (y : ℝ) :
    (↑((1 / ‖y‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((y ^ 2)⁻¹) := by
  have h : (((1 / ‖y‖₊) ^ 2 : ℝ≥0) : ℝ) = (y ^ 2)⁻¹ := by
    rw [one_div, NNReal.coe_pow, NNReal.coe_inv, coe_nnnorm, Real.norm_eq_abs, inv_pow, sq_abs]
  rw [← ENNReal.ofReal_coe_nnreal, h]

/-- Changing variables through the actual real developing map gives the
genuine upper-half-plane area on any injective measurable chart piece. -/
theorem actualWPClosedDevelopingChart_volume_eq_lintegral
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : H × E₂ → E₂) (θ : H) (D : E₂ → ℍ) {B : Set E₂} (hB : MeasurableSet B)
    (hF : ∀ x ∈ B, HasFDerivWithinAt (fun y => F (θ, y))
      (actualWPClosedExteriorChartDerivative F (θ, x)) B x)
    (hInj : InjOn (fun x => F (θ, x)) B)
    (hD : ∀ x ∈ B, F (θ, x) = ((D x).re, (D x).im)) :
    (volume : Measure ℍ) (D '' B) =
      ∫⁻ x in B, ENNReal.ofReal (actualWPClosedDevelopingAreaDensity F (θ, x)) := by
  let C := Complex.measurableEquivRealProd
  let P := UpperHalfPlane.coe '' (D '' B)
  let Y := (fun y => F (θ, y)) '' B
  let g := fun y : E₂ => ENNReal.ofReal ((y.2 ^ 2)⁻¹)
  have hIm : C '' P = Y := by
    simp only [P, Y, image_image]
    exact (show EqOn (C ∘ UpperHalfPlane.coe ∘ D) (fun x => F (θ, x)) B from
      fun x hx => (hD x hx).symm).image_eq
  have hPre : (C : ℂ → E₂) ⁻¹' Y = P := by
    rw [← hIm, C.injective.preimage_image]
  have hMeasure : Measure.map (C : ℂ → E₂) volume = volume :=
    Complex.volume_preserving_equiv_real_prod.map_eq
  calc
    _ = ∫⁻ u in P, (↑((1 / ‖u.im‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) :=
      UpperHalfPlane.volume_eq_lintegral (D '' B)
    _ = ∫⁻ u in P, g (C u) := by
      apply lintegral_congr
      intro u
      exact real_height_density u.im
    _ = ∫⁻ x in Y, g x := by
      rw [← hMeasure, C.measurableEmbedding.restrict_map,
        MeasurableEmbedding.lintegral_map C.measurableEmbedding, hPre]
    _ = ∫⁻ x in B,
        ENNReal.ofReal |(actualWPClosedExteriorChartDerivative F (θ, x)).det| * g (F (θ, x)) := by
      let : (volume : Measure E₂).IsAddHaarMeasure := by
        rw [← hMeasure]
        exact Complex.equivRealProdCLM.isAddHaarMeasure_map (volume : Measure ℂ)
      exact lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure E₂) hB hF hInj g
    _ = _ := by
      apply lintegral_congr
      intro x
      dsimp only [g, actualWPClosedDevelopingAreaDensity]
      rw [← ENNReal.ofReal_mul (abs_nonneg _), div_eq_mul_inv]

end WP.V5.GenuineChildCut
