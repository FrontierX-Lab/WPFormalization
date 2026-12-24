import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossTailSlot
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFixedPolynomial

/-! Uniform control of all angular coefficients after a continuous background perturbation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology WP.External Filter MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree Annuli Boundary
variable {d : ℕ}
local notation "E" => RealModel d

def manyFactor (d : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), ∑ j : Fin (d + 1), ‖stationaryWeight k j‖

theorem manyFactor_nonneg (d : ℕ) : 0 ≤ manyFactor d :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem many_sample_bound {Q A T : Alt d 2} {β : Alt d 1} {ξ : E →L[ℝ] ℝ}
    {R U w m b : ℝ} (hA : ‖A‖ ≤ R) (hT : ‖T‖ ≤ U) (hb : 0 ≤ b) (k : ℕ)
    (hh : ∀ P : Alt d 2, ‖P‖ ≤ R + (d : ℝ) * U →
      ‖w * flux (Q + P) 0 β ξ‖ ≤ m ^ 2 * b) :
    ‖w * bendCoeff (Q + A) T β ξ k‖ ≤ m ^ 2 * (manyFactor d * b) := by
  by_cases hk : d < k
  · have hd : (bendPolynomial (Q + A) T β ξ).natDegree ≤ d := by
      cases d with
      | zero => exact (Polynomial.natDegree_zero (R := ℝ)).le
      | succ j => exact Nat.le_succ_of_le (bendPoly_degree _ _ _ j (bendPair ξ))
    rw [bendCoeff,Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk),mul_zero,norm_zero]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (manyFactor_nonneg _) hb)
  have ht : (∑ j : Fin (d + 1), ‖stationaryWeight k j‖) ≤ manyFactor d :=
    Finset.single_le_sum (f := fun i => ∑ j : Fin (d + 1), ‖stationaryWeight i j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hk)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hb)
    (sq_nonneg _))
  simp only [bendCoeff_stationary,Finset.sum_mul,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hp : ‖A + node j • T‖ ≤ R + (d : ℝ) * U := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    exact add_le_add hA (mul_le_mul (node_limit j) hT (norm_nonneg _) (by positivity))
  rw [add_assoc Q,mul_left_comm w,norm_mul,mul_left_comm (m ^ 2)]
  exact mul_le_mul_of_nonneg_left (hh _ hp) (norm_nonneg _)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
