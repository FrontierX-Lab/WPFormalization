import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCap

/-! Local Stokes formula for the transgression between two closed forms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology WP.External Filter MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d : ℕ}
local notation "E" => RealModel d

variable {U : Set (RealModel d)} {Q T : RealModel d → Alt d 2}
    {η : RealModel d → Alt d 1} {w : RealModel d → ℝ}

theorem chart_flux_zero (hd : 0 < d) (ho : IsOpen U) (hw : Test w U)
    (hq : ∀ y ∈ U, Differentials Q 0 y) (ht : ∀ y ∈ U, Differentials η T y) :
    let F := fun y => flux (Q y) (T y) (η y) (fderiv ℝ w y) +
      w y * (liouville (Q y + T y) - liouville (Q y))
    Integrable F ∧ (∫ y, F y) = 0 := by
  cases d with
  | zero => exact (lt_irrefl 0 hd).elim
  | succ j =>
    let e := Pi.basisFun ℝ (Fin (2 * j + 1 + 1))
    have h := fun y hy => (hq y hy).transgression (ht y hy) j
    dsimp only
    simp_rw [← flux_test]
    refine ⟨(tested_integrable hw h e).div_const _, ?_⟩
    rw [integral_div, chart_zero ho h hw e, zero_div]

theorem chart_flux_continuous {x : E} {ξ : E → E →L[ℝ] ℝ}
    (hq : Differentials Q 0 x) (ht : Differentials η T x) (hξ : ContinuousAt ξ x) :
    ContinuousAt (fun y => flux (Q y) (T y) (η y) (ξ y)) x := by
  have hb : Differentials (Q + T) 0 x := by simpa only [add_zero] using hq.add ht.closed
  simpa only [boundaryFlux, Pi.add_apply, add_sub_cancel_left] using boundary_continuous hq hb ht hξ

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
