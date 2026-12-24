import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointClosedContinuation

/-! The linear term of the pointed pencil is the closed top integral times 2g−2. -/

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

include h in
theorem linear_term :
    (continuation g).coeff 1 = (2 * (g : ℝ) - 2) * boundaryValue g 0 0 := by
  have hd : WP.dimension g 1 = (N) + 1 := Collision.dimension_succ h
  rw [continuation,hd,coeff_C_mul,pencil_first,
    _root_.smul_pow,smul_mul_assoc,map_smul,
    smul_eq_mul,dilaton h,closed_value g h]
  rw [(B₀).wolpert,_root_.smul_pow,map_smul,smul_eq_mul,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ]
  have hn : ((N : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  field_simp

include h in
theorem slope :
    HasDerivAt (fun t => (continuation g).eval t)
      ((2 * (g : ℝ) - 2) * boundaryValue g 0 0) 0 := by
  have H := (continuation g).hasDerivAt 0
  simpa only [← coeff_zero_eq_eval_zero,coeff_derivative,Nat.zero_add,
    Nat.cast_zero,zero_add,mul_one,linear_term h] using H

end ClosedFibre
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
