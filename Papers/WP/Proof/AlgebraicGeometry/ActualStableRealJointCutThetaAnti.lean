import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaMoment

/-! The reflected divided-power polynomial is a finite zero-parameter convolution. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

open Finset

open Leading

theorem anti_even_terms (f : ℕ → ℝ) (n : ℕ) (hf : ∀ j, f (2 * j + 1) = 0) :
    ∑ i ∈ range (2 * n), f i = ∑ j ∈ range n, f (2 * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,hf,add_zero,sum_range_succ,ih,sum_range_succ]

theorem anti_kernel (k : ℕ) (a : ℝ) :
    2 * anti (2 * k + 1) a / (2 * k + 1).factorial =
      ∑ l ∈ range (k+2), kernelWeight l * M (2 * (k + 1 - l) + 1) a := by
  rw [sum_range_succ',add_comm _ (kernelWeight 0 * _),anti,
    show 2*k+1+1 = 2*(k+1) by omega,anti_even_terms]
  · rw [mul_add,add_div,first_kernel,show 2*k+1+2 = 2*(k+1-0)+1 by omega,mul_sum,
      Finset.sum_div]
    refine congrArg (_ + ·) (sum_congr rfl (fun j hj => ?_))
    exact next_kernel k j (mem_range_succ_iff.mp hj) a
  intro j
  have he : Even (2*k+1-(2*j+1)) := ⟨k-j,by omega⟩
  rw [he.neg_pow,sub_self,zero_mul,mul_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
