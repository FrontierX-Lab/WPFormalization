import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaSingle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingShift

/-! Extraction at either label uses the signed shifts, including both zero exponents. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

open Finset

open Leading

theorem pick_twin (p n : ℕ) (y : ℝ) :
    pick p (fun x => twin n x y) =
      if p ≤ n then ((2 : ℝ) * (n-p : ℕ) + 1) * D (n-p) y else 0 := by
  cases n with
  | succ n => simpa only [pair,gap_D,twin] using pick_pair p n y
  | zero =>
    have he (x) : twin 0 x y = D 0 x * y := by
      change y / 2 * (M 1 (x + y) + M 1 (x - y)) = M 1 x * y
      rw [M_one,M_one,M_one]
      ring
    simp_rw [he]
    rw [pick_factor p y (D 0),pick_D]
    cases p with
    | zero =>
      simp only [le_refl,Nat.sub_zero,Nat.cast_zero,mul_zero,zero_add,↓reduceIte,one_mul]
      exact (M_one _).symm
    | succ p => simp

theorem pick_twice (p b n : ℕ) :
    pick b (fun y => pick p (fun x => twin n x y)) =
      if n = p+b then (2 : ℝ) * b + 1 else 0 := by
  simp_rw [pick_twin]
  by_cases h : p ≤ n
  · simp only [h,↓reduceIte,pick_const,pick_D]
    by_cases he : n-p = b
    · rw [he,ite_eq_left rfl,mul_one,ite_eq_left (show n = p+b by omega)]
    simp [he,show n ≠ p+b by omega]
  simp only [h,↓reduceIte,show n ≠ p+b by omega]
  exact (pick b).map_zero

theorem pick_single (p b k : ℕ) :
    pick b (fun y => pick p (fun x => x * (y * single k x y))) =
      ∑ l ∈ range (k+2), kernelWeight l *
        (if k+1 = p+l+b then (2 : ℝ) * b + 1 else 0) := by
  have he (y) : pick p (fun x => x * (y * single k x y)) =
      ∑ l ∈ range (k+2), kernelWeight l * pick p (fun x => twin (k+1-l) x y) := by
    simp_rw [single_kernel]
    rw [pick_sum p _ (fun l x => kernelWeight l * twin (k+1-l) x y)]
    exact sum_congr rfl fun _ _ => pick_const _ _ _
  simp_rw [he]
  rw [pick_sum b _ (fun l y => kernelWeight l * pick p (fun x => twin (k+1-l) x y))]
  refine sum_congr rfl fun l hl => ?_
  rw [pick_const,pick_twice]
  have hh := mem_range.mp hl
  simp only [show k+1-l = p+b ↔ k+1 = p+l+b by omega]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
