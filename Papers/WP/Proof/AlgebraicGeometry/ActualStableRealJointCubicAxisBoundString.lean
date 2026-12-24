import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedHigher

/-! The string recursion with any fixed set of positive and zero exponents. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.AxisBound

open Universal

open Bessel (b b_deriv picked dropOne picked_eq)
open PowerSeries
variable (P : PsiTheory) (g : ℕ)

private theorem lower_at (d L : List ℕ) {j : ℕ} (hj : j < d.length) :
    defect P g ((d.map Int.ofNat).set j ((d.map Int.ofNat)[j]! - 1) ++ L.map Int.ofNat) =
      if d[j]! = 0 then 0 else signed P g (d.set j (d[j]! - 1) ++ L) := by
  have hget : (d.map Int.ofNat)[j]! = (d[j]! : ℤ) := by simp [hj]
  rw [hget]
  split
  next h =>
    apply defect_vanish P
    exact Or.inr (Or.inl ⟨_, List.mem_append_left _
      (List.mem_set (by simpa only [List.length_map] using hj) _), by norm_num [h]⟩)
  next h =>
    unfold signed
    rw [List.map_append, List.map_set]
    have hc : ((d[j]! - 1 : ℕ) : ℤ) = (d[j]! : ℤ) - 1 := by omega
    simp only [Int.ofNat_eq_natCast, hc]

private theorem puncture (hg : 3 ≤ g) (d : List ℕ) {N : ℕ} (l : Fin N → ℕ) :
    signed P g ((0 :: d) ++ backgroundDegrees l) =
      (∑ j ∈ Finset.range d.length, if d[j]! = 0 then 0 else
        signed P g (d.set j (d[j]! - 1) ++ backgroundDegrees l)) +
      ∑ i : Fin N, (l i : ℝ) * signed P g
        (((i.val+1) :: d) ++ backgroundDegrees (dropOne l i)) := by
  have h := defect_marked P g (d.map Int.ofNat) (by unfold Stable; omega) l
  rw [List.length_map] at h
  unfold signed
  rw [List.cons_append,List.map_cons,List.map_append]
  refine h.trans (congrArg₂ (· + ·) ?_ ?_)
  · exact Finset.sum_congr rfl fun _ hj => lower_at P g _ _ (Finset.mem_range.mp hj)
  apply Finset.sum_congr rfl
  intro i _
  rw [List.map_append,List.map_cons,Int.ofNat_eq_natCast,dropOne]

private theorem series_string (hg : 3 ≤ g) (d : List ℕ) (N : ℕ) :
    series P g (0 :: d) N =
      (∑ j ∈ Finset.range d.length, if d[j]! = 0 then 0 else
        series P g (d.set j (d[j]! - 1)) N) +
      ∑ i : Fin N, b i.val * series P g ((i.val+1) :: d) (N-(i.val+1)) := by
  have ho (j : ℕ) :
      (if d[j]! = 0 then 0 else series P g (d.set j (d[j]! - 1)) N) =
        ∑ l ∈ backgrounds N, C (if d[j]! = 0 then 0 else
          signed P g (d.set j (d[j]! - 1) ++ backgroundDegrees l)) * Bessel.weight l := by
    by_cases h : d[j]! = 0
    · simp [h]
    simp only [h,ite_false]
    rfl
  simp_rw [ho,← pick_series,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ),series,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [puncture P g hg,map_add,add_mul,map_sum,map_sum,Finset.sum_mul,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_natCast,mul_right_comm,picked_eq]
  ring

theorem series_step (hg : 3 ≤ g) (d : List ℕ) (m : ℕ) :
    series P g (0 :: d) (m+1) =
      (∑ j ∈ Finset.range d.length, if d[j]! = 0 then 0 else
        series P g (d.set j (d[j]! - 1)) (m+1)) +
      (derivative (series P g d m) +
        (↑(2*g-2 : ℕ) + (d.length : PowerSeries ℝ)) * b 0 * series P g d m) := by
  rw [series_string P g hg,Fin.sum_univ_succ]
  simp only [Fin.val_zero,zero_add,Nat.add_sub_cancel,Fin.val_succ,Nat.add_sub_add_right]
  rw [series_dilaton P g hg,series_deriv]
  simp_rw [b_deriv,add_mul (b _),Finset.sum_add_distrib]
  rw [mul_add,Finset.mul_sum]
  simp only [mul_assoc]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.AxisBound
