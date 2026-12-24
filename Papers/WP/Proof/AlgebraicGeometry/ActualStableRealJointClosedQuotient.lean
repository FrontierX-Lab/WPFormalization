import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointClosedSlope

/-! Removing the simple vanishing factor gives the closed pairing at zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory

open Polynomial Leading

namespace ClosedFibre

variable {g : ℕ} (h : WP.Stable g 0)

local notation "D" => cohomologyData g 1
local notation "B₀" => cohomologyData g 0
local notation "N" => WP.dimension g 0
local notation "α" => (2 * Real.pi ^ 2)

def quotient (g : ℕ) := (continuation g).divX

include h in
theorem quotient_degree : (quotient g).natDegree ≤ (N) := by
  have hd : WP.dimension g 1 = (N) + 1 := Collision.dimension_succ h
  have hh := Nat.sub_le_sub_right (degree g) 1
  rw [hd,Nat.add_sub_cancel] at hh
  exact natDegree_divX_eq_natDegree_tsub_one.trans_le hh

include h in
theorem quotient_zero :
    (quotient g).eval 0 = (2 * (g : ℝ) - 2) * boundaryValue g 0 0 := by
  rw [quotient,← coeff_zero_eq_eval_zero,coeff_divX]
  exact linear_term h

include h in
theorem recover (t : ℝ) :
    (quotient g).eval t * t = (continuation g).eval t := by
  have e := congrArg (Polynomial.eval t) (divX_mul_X_add (continuation g))
  rw [coeff_zero_eq_eval_zero,zero_at_collapse h,eval_add,eval_C,add_zero,eval_mul,eval_X] at e
  exact e

include h in
theorem quotient_pointed (L : Fin 1 → ℝ) :
    (quotient g).eval ((α) + L 0 ^ 2 / 2) =
      boundaryValue g 1 L / ((α) + L 0 ^ 2 / 2) := by
  rw [eq_div_iff (by positivity),recover h,pointed h]

end ClosedFibre
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
