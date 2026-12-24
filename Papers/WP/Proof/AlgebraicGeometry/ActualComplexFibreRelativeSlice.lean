import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreEnergyIntegral

/-! Restriction of the complex Hessian to the vertical coordinate line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "a" => ver E 1
local notation "b" => ver E Complex.I

variable {f : E × ℂ → ℝ} {J : E →L[ℝ] E} (y : E)

def restrict (f : E × ℂ → ℝ) (z : ℂ) := f (y, z)

theorem restrict_dir (hf : ContDiff ℝ ∞ f) (w : ℂ) :
    dir w (restrict y f) = restrict y (dir (ver E w) f) := by
  funext z
  let G := fun w : ℂ => (y, w)
  have hg : HasFDerivAt G (ContinuousLinearMap.inr ℝ E ℂ) z := by
    simpa [G, ContinuousLinearMap.inr] using
      (hasFDerivAt_const (𝕜 := ℝ) y z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have hd := ((hf.differentiable (by simp) (y, z)).hasFDerivAt.comp (f := G) z hg)
  exact congrArg (fun L : ℂ →L[ℝ] ℝ => L w) hd.fderiv

theorem restrict_hessian (J : E →L[ℝ] E) (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    hessian Radial.J (restrict y f) 1 Complex.I z =
      hessian (product J) f a b (y, z) := by
  have he (v : ℂ) : product J (ver E v) = ver E (Radial.J v) := Prod.ext (map_zero J) rfl
  simp only [hessian, he, restrict_dir y hf, restrict_dir y (smooth_dir hf _)]
  rfl

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
