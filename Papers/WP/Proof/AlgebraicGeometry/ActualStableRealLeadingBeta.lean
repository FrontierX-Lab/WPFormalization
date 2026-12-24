import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingProduct

/-! The triangle and signed boundary kernels on odd divided powers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}

def M (n : ℕ) (x : ℝ) := x ^ n / (n.factorial : ℝ)

@[simp] theorem M_zero (x : ℝ) : M 0 x = 1 := by simp [M]
@[simp] theorem M_one (x : ℝ) : M 1 x = x := by simp [M]
@[simp] theorem M_at_zero (k : ℕ) : M (k + 1) 0 = 0 := by simp [M]

@[fun_prop] theorem continuous_M (n : ℕ) : Continuous (M n) := by
  unfold M
  fun_prop

theorem deriv_M (n : ℕ) (x : ℝ) : HasDerivAt (M (n + 1)) (M n x) x := by
  have h := (hasDerivAt_pow (n + 1) x).div_const (↑(n + 1).factorial : ℝ)
  unfold M
  convert h using 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
  field_simp

theorem convolution (n m : ℕ) (x : ℝ) :
    (∫ t in 0..x, M n t * M m (x - t)) = M (n + m + 1) x := by
  induction m generalizing n with
  | zero =>
    simp only [M_zero, mul_one, Nat.add_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => deriv_M n t) ((continuous_M n).intervalIntegrable _ _), M_at_zero, sub_zero]
  | succ m ih =>
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := 0) (b := x) (u := M (n + 1)) (v := fun t => M (m + 1) (x - t))
      (u' := M n) (v' := fun t => -M m (x - t))
      (continuous_M _).continuousOn (by fun_prop)
      (fun t _ => deriv_M n t) (fun t _ => by
        simpa [Function.comp_def] using
          (deriv_M m (x - t)).comp t ((hasDerivAt_id' t).const_sub x))
      ((continuous_M n).intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    simp only [mul_neg, intervalIntegral.integral_neg, sub_self, M_at_zero,
      mul_zero, zero_mul, sub_zero, zero_sub, neg_inj] at h
    rw [← h, ih]
    congr 2
    omega

def gap (x : ℝ) (f : ℝ → ℝ) : ℝ := ∫ t in 0..x, f t * (x - t)

def pair (x y : ℝ) (f : ℝ → ℝ) : ℝ := y / 2 * (gap (x + y) f + gap (x - y) f)

def triangle (x : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in 0..x, gap (x - t) (f t)

theorem gap_D (k : ℕ) (x : ℝ) : gap x (D k) = D (k + 1) x := by
  have h := convolution (2 * k + 1) 1 x
  simp only [M_one] at h
  rw [show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by omega] at h
  exact h

theorem gap_const (x r : ℝ) (f : ℝ → ℝ) :
    gap x (fun t => r * f t) = r * gap x f := by
  simp only [gap, mul_assoc, intervalIntegral.integral_const_mul]

theorem triangle_D (u v : ℕ) (x : ℝ) :
    triangle x (fun t s => D u t * D v s) = D (u + v + 2) x := by
  simp only [triangle, gap_const, gap_D]
  have h := convolution (2 * u + 1) (2 * (v + 1) + 1) x
  rw [show 2 * u + 1 + (2 * (v + 1) + 1) + 1 = 2 * (u + v + 2) + 1 by omega] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
