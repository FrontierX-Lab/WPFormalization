import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderContraction

/-! The alternating factorial weights cancel each intermediate Liouville coefficient. -/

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

def orderFactor (j : ℕ) : ℝ := (-1 : ℝ) ^ j * j.factorial

def orderWeight (j : ℕ) : ℝ := (-1 : ℝ) ^ j * (j + 1).factorial

theorem orderWeight_eq (j : ℕ) : orderWeight j = orderFactor j * ((j : ℝ) + 1) := by
  rw [orderWeight,orderFactor,Nat.factorial_succ]
  push_cast
  ring

theorem orderFactor_succ (j : ℕ) : orderFactor (j + 1) = -orderWeight j := by
  rw [orderWeight,orderFactor,pow_succ]
  ring

theorem order_cancel (n : ℕ) (u p b e : ℕ → ℝ)
    (h : ∀ j : ℕ, ((j : ℝ) + 1) * b j = p j + e j) :
    (∑ j ∈ Finset.range (n + 1), orderWeight j * (u j * b j + u (j + 1) * p (j + 1))) -
      u 0 * p 0 - orderWeight n * u (n + 1) * p (n + 1) =
      ∑ j ∈ Finset.range (n + 1), orderFactor j * u j * e j := by
  induction n with
  | zero =>
    have hf : orderFactor 0 = 1 := by simp [orderFactor]
    have hw : orderWeight 0 = 1 := by simp [orderWeight]
    simp only [zero_add,Finset.range_one,Finset.sum_singleton,hf,hw,one_mul]
    have h₀ := h 0
    simp only [Nat.cast_zero,zero_add,one_mul] at h₀
    rw [h₀]
    ring
  | succ n ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [← ih,orderWeight_eq (n + 1)]
    have h₁ := h (n + 1)
    rw [orderFactor_succ]
    linear_combination -orderWeight n * u (n + 1) * h₁

def orderRemainder (Q T : Alt d 2) (β : Alt d 1) (ξ : E →L[ℝ] ℝ) (Y : E) (j : ℕ) :=
  (β ![Y] - 1) * orderVolume Q T j +
    ((j : ℝ) + 1) * bendCoeff Q T β (ξ + capSlot Q Y) j +
    (j : ℝ) * bendCoeff Q T β (capSlot T Y) (j - 1)

theorem order_telescope (Q T : Alt d 2) (β : Alt d 1) (ξ : E →L[ℝ] ℝ) (Y : E)
    (w : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), orderWeight j *
      (w * (u j * bendCoeff Q T β ξ j) - u (j + 1) * (w * -orderVolume Q T (j + 1)))) -
      u 0 * (w * liouville Q) + orderWeight n * u (n + 1) * (w * -orderVolume Q T (n + 1)) =
      ∑ j ∈ Finset.range (n + 1), orderFactor j * u j * (w * orderRemainder Q T β ξ Y j) := by
  have he := order_cancel n u (fun j => w * orderVolume Q T j)
    (fun j => w * bendCoeff Q T β ξ j) (fun j => w * orderRemainder Q T β ξ Y j)
    (fun j => by
      unfold orderRemainder
      linear_combination w * order_contraction Q T β ξ Y j)
  rw [orderVolume_zero] at he
  simp only [mul_neg,sub_neg_eq_add,mul_left_comm w,← sub_eq_add_neg]
  exact he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
