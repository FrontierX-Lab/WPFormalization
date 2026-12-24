import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualCLGLifetimeCoupling
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ScaledPlaneSnakeLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ScaledPlane

/-! Scaling of the original proper plane source from scaling of the same
original lifetime marginal. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open WP.V5.Brownian.TangentCoding

/-- Exact source-law scaling on the actual proper plane carriers. The
only probabilistic input is scaling of the specified lifetime marginal. -/
theorem actual_planeSnakeProperLaw_dilation (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ))
    (ν : ProbabilityMeasure PlaneSnakeTransientLifetime) (μP : ProbabilityMeasure NonnegativeProperPlanePaths)
    (hLife : ν.toMeasure.map (scaledPlaneSnakeLifetime Λ hΛ) = ν.toMeasure)
    (hPlane : μP.toMeasure.map (fun w => w.val.val) = (planeSnakeLifetimeLabelLaw ν).toMeasure.map
      (fun w => (w.1.val.val, w.2))) :
    μP.toMeasure.map (dilatedProperPlane Λ hΛ) = μP.toMeasure := by
  let raw (w : PlaneSnakeTransientLifetime × C(ℝ, ℝ)) : LifetimeLabelPaths := (w.1.val.val, w.2)
  let drop (w : NonnegativeProperPlanePaths) : LifetimeLabelPaths := w.val.val
  let shape (w : LifetimeLabelPaths) : LifetimeLabelPaths :=
    (scaledRadialLifetime Λ w.1, scaledFiniteSnakeLabels Λ w.2)
  let lift (w : PlaneSnakeTransientLifetime × C(ℝ, ℝ)) : PlaneSnakeTransientLifetime × C(ℝ, ℝ) :=
    (scaledPlaneSnakeLifetime Λ hΛ w.1, scaledFiniteSnakeLabels Λ w.2)
  let scale := dilatedProperPlane Λ hΛ
  have hraw : Measurable raw :=
    ((measurable_subtype_coe.comp measurable_subtype_coe).comp measurable_fst).prodMk measurable_snd
  have hdrop : Measurable drop := measurable_subtype_coe.comp measurable_subtype_coe
  have hshape : Measurable shape := ((measurable_scaledRadialLifetime _).comp measurable_fst).prodMk
    ((measurable_scaledFiniteSnakeLabels _).comp measurable_snd)
  have hlift : Measurable lift := ((measurable_scaledPlaneSnakeLifetime _ hΛ).comp measurable_fst).prodMk
    ((measurable_scaledFiniteSnakeLabels _).comp measurable_snd)
  have hscale : Measurable scale := measurable_dilatedProperPlane Λ hΛ
  have hν : ν.map (scaledPlaneSnakeLifetime Λ hΛ) = ν := Subtype.ext hLife
  have hliftLaw : (planeSnakeLifetimeLabelLaw ν).toMeasure.map lift = (planeSnakeLifetimeLabelLaw ν).toMeasure := by
    exact (planeSnakeLifetimeLabelLaw_dilation Λ hΛ ν).trans (congrArg
      (fun L => (planeSnakeLifetimeLabelLaw L).toMeasure) hν)
  apply planeProper_map_injective
  change (μP.toMeasure.map scale).map drop = μP.toMeasure.map drop
  calc
    _ = (μP.toMeasure.map drop).map shape := by
      rw [Measure.map_map hdrop hscale, Measure.map_map hshape hdrop]
      rfl
    _ = ((planeSnakeLifetimeLabelLaw ν).toMeasure.map raw).map shape := congrArg (Measure.map shape) hPlane
    _ = ((planeSnakeLifetimeLabelLaw ν).toMeasure.map lift).map raw := by
      rw [Measure.map_map hshape hraw, Measure.map_map hraw hlift]
      rfl
    _ = _ := by rw [hliftLaw]; exact hPlane.symm

end WP.V5.Brownian.BC.WPQStarClassCoupling
