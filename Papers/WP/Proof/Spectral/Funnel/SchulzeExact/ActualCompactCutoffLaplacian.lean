import Papers.WP.Proof.Spectral.ActualQuotientPDE
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CompactChartLaplacianProduct
import Mathlib.Tactic.FieldSimp

/-! On the literal upstairs chart, the Euclidean Laplacian of a cutoff
uses the actual graph companion and the first derivatives of the test. -/

noncomputable section
set_option autoImplicit false

open Set Complex
open scoped MatrixGroups UpperHalfPlane ContDiff

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

/-- The graph companion in the positive hyperbolic sign convention
determines the ordinary flat Laplacian of the cutoff in the same upstairs
chart. The inverse height factor is the literal conformal coefficient. -/
theorem actual_compact_cutoff_euclidean_laplacian (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u v : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hΔ : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = v (OrbitSurface.projection Γ z))
    (η : ℂ → ℂ) (hη : ContDiffOn ℝ 2 η ActualPDE.upperHalfPlaneSet) (z : ℍ) :
    let f := ActualPDE.zeroExtendedLift Γ u
    Laplacian.laplacian (η * f) (z : ℂ) =
      Laplacian.laplacian η (z : ℂ) * f (z : ℂ) -
        η (z : ℂ) * ((z.im : ℂ) ^ 2)⁻¹ * v (OrbitSurface.projection Γ z) +
        2 * (chartDirectionalDerivative 1 η (z : ℂ) * chartDirectionalDerivative 1 f (z : ℂ) +
          chartDirectionalDerivative I η (z : ℂ) * chartDirectionalDerivative I f (z : ℂ)) := by
  dsimp only
  let f := ActualPDE.zeroExtendedLift Γ u
  have hD : ContDiffOn ℝ 2 f ActualPDE.upperHalfPlaneSet := hu.1.of_le (by simp)
  have hUp : IsOpen ActualPDE.upperHalfPlaneSet := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hz : (z : ℂ) ∈ ActualPDE.upperHalfPlaneSet := z.im_pos
  have hEq := hΔ z
  change -((z.im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian f (z : ℂ) =
    v (OrbitSurface.projection Γ z) at hEq
  have hHeight : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  have hFlat : Laplacian.laplacian f (z : ℂ) =
      -((z.im : ℂ) ^ 2)⁻¹ * v (OrbitSurface.projection Γ z) := by
    rw [← hEq,Complex.ofReal_pow]
    field_simp [hHeight]
  rw [chart_laplacian_mul η f ActualPDE.upperHalfPlaneSet hUp (z : ℂ) hz hη hD,hFlat]
  ring

end WP.V5.Spectral.SchulzeExact
