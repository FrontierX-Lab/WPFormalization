import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaSingle

/-! Symmetric shifts as a bivariate divided-power polynomial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

open Finset

open Leading

theorem twin_sum (n : ℕ) (x y : ℝ) :
    twin n x y =
      ∑ j ∈ range (n+1), ((2:ℝ)*j+1) * D j y * D (n-j) x := by
  rw [twin,D,D,← add_div,add_comm x y,sub_eq_add_neg,add_comm x (-y),add_pow,add_pow,
    ← sum_add_distrib,show 2*n+1+1 = 2*(n+1) by omega,anti_even_terms]
  · rw [Finset.sum_div,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have h := mem_range.mp hj
    have he : ((2*n+1).choose (2*j) : ℝ) * (2*j).factorial *
        (2*n+1-2*j).factorial = (2*n+1).factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show 2*j ≤ 2*n+1 by omega)
    rw [(even_two_mul j).neg_pow,D,D,show 2*(n-j)+1 = 2*n+1-2*j by omega,
      pow_succ y,Nat.factorial_succ (2*j)]
    push_cast
    field_simp
    rw [← he]
    ring
  intro j
  rw [(show Odd (2*j+1) from ⟨j,rfl⟩).neg_pow]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
