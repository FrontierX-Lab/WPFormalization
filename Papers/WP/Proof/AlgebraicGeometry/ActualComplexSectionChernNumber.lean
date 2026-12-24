import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionAngular

/-! The first Chern integral across a transverse zero in a smooth complex coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open InnerProductSpace
open WP.Geometry.Cohomology ContinuousAlternatingMap MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Radial


variable {R : ℝ} (hR : 0 < R)

include hR in
theorem chern_one {a : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℂ}
    (ha : ContDiff ℝ ∞ a)
    (hb : ∀ z : ℂ, R < ‖z‖ → a z = complexLineGaugeForm (fun w : ℂ => w⁻¹) z) :
    Integrable (fun z => realLineChernForm a z ![1,Complex.I]) ∧
      (∫ z, realLineChernForm a z ![1,Complex.I]) = 1 := by
  let b := fun z => realChernCoefficient.compContinuousAlternatingMap (a z)
  have hc : ContDiff ℝ ∞ b :=
    (ContinuousLinearMap.compContinuousAlternatingMapCLM
      ℝ ℂ ℂ ℝ (Fin 1) realChernCoefficient).contDiff.comp ha
  have hd : (fun z => realLineChernForm a z ![1,Complex.I]) =
      fun z => extDeriv b z ![1,Complex.I] := by
    funext z
    unfold b
    rw [extDeriv_compContinuousAlternatingMap _ _ (ha.differentiable (by simp) z)]
    rfl
  rw [hd]
  apply integral_of_boundary hR hc
  intro z hz
  unfold b
  rw [hb z hz,angular_gauge hR hz]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Radial
