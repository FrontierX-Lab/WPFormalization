import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointClosedPullPair

/-! The signed one-point polynomial in the coordinate 2π² + L²/2. -/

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

def continuation (g : ℕ) : ℝ[X] :=
  let T := cohomologyData g 1
  C (((WP.dimension g 1).factorial : ℝ)⁻¹) *
    pencil ((α) • (T.kappa₁ - T.psi 0)) (T.psi 0) (WP.dimension g 1) T.integral

theorem degree (g : ℕ) :
    (continuation g).natDegree ≤ WP.dimension g 1 := by
  unfold continuation
  exact (natDegree_C_mul_le _ _).trans (pencil_degree _ _ _ _)

include h in
theorem pointed (L : Fin 1 → ℝ) :
    (continuation g).eval ((α) + L 0 ^ 2 / 2) = boundaryValue g 1 L := by
  rw [continuation,eval_mul,eval_C,pencil_eval,boundaryValue,
    ← physical_shifted_class_integral_eq_boundary_polynomial (D) (Collision.stable_succ h),
    Fin.sum_univ_one,(D).wolpert,smul_sub,add_smul,← add_assoc,sub_add_cancel]
  exact (div_eq_inv_mul _ _).symm

include h in
theorem zero_at_collapse : (continuation g).eval 0 = 0 := by
  rw [continuation,eval_mul,eval_C,pencil_eval,zero_smul,add_zero,
    _root_.smul_pow,map_smul,string h,smul_zero,mul_zero]

end ClosedFibre
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
