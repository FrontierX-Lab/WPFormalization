import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaAnti
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutFinite

/-! Cancellation of the physical normalization before odd coefficient extraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

open Finset

open Leading

def twin (b : ℕ) (x y : ℝ) := y / 2 * (D b (x+y) + D b (x-y))

theorem single_kernel (k : ℕ) (x y : ℝ) :
    x * (y * single k x y) =
      ∑ l ∈ range (k+2), kernelWeight l * twin (k+1-l) x y := by
  by_cases hx : x = 0
  · subst x
    have hz (b : ℕ) : twin b 0 y = 0 := by
      rw [twin,zero_add,zero_sub,D,D,(show Odd (2*b+1) from ⟨b,rfl⟩).neg_pow,
        neg_div,add_neg_cancel,mul_zero]
    simp [hz]
  have he (a : ℝ) :
      2 * anti (2*k+1) a / (2*k+1).factorial =
        ∑ l ∈ range (k+2), kernelWeight l * D (k+1-l) a := anti_kernel k a
  have hs := congrArg₂ (· + ·) (he (x+y)) (he (x-y))
  rw [← sum_add_distrib] at hs
  calc
    _ = y / 2 * (2 * anti (2*k+1) (x+y) / (2*k+1).factorial +
        2 * anti (2*k+1) (x-y) / (2*k+1).factorial) := by
      rw [single,closedValue]
      field_simp
    _ = _ := by
      rw [hs,mul_sum]
      exact sum_congr rfl fun l _ => by unfold twin; ring

theorem single_zero_kernel (k : ℕ) (x : ℝ) :
    x * single k x 0 =
      ∑ l ∈ range (k+2), kernelWeight l * D (k+1-l) x := by
  by_cases hx : x = 0
  · subst x
    have hz (b : ℕ) : D b 0 = 0 := M_at_zero _
    simp [hz]
  refine Eq.trans ?_ (anti_kernel k x)
  rw [single,closedValue,sub_zero,add_zero]
  field_simp
  ring

theorem both_kernel (u v : ℕ) (x : ℝ) :
    x * both u v x =
      ∑ l ∈ range (u+v+3), kernelWeight l * D (u+v+2-l) x :=
  single_zero_kernel (u+v+1) x

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
