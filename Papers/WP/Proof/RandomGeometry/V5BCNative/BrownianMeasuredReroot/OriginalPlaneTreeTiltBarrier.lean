import Mathlib

/-! Supersolutions for the critical rooted ordered-tree recursion with
uniform ternary increments. Root labels below zero are forbidden. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

def base (x : ℤ) : ℝ :=
  if 0 ≤ x then 2 - 4 / (((x : ℝ) + 2) * (x + 3)) else 0

def cap (x : ℤ) : ℝ :=
  if 0 ≤ x then 2 - 1 / ((x : ℝ) + 2) ^ 2 else 0

def weight (R : ℕ) : ℝ := 1 + 1 / (2 * ((R : ℝ) + 2) ^ 4)

def tilt (R : ℕ) (x : ℤ) : ℝ :=
  if 0 ≤ x then if x ≤ R then weight R else 1 else 0

def atom (x : ℤ) : ℝ := if 0 ≤ x then 1 else 0

def offspring (x : ℤ) (m : Fin 3) : ℤ := x + m.val - 1

theorem weight_ge (R : ℕ) : 1 ≤ weight R := le_add_of_nonneg_right (by positivity)

theorem base_nonneg (x : ℤ) : 0 ≤ base x := by
  unfold base
  split
  · next h =>
    have hx : (0 : ℝ) ≤ x := by exact_mod_cast h
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
  · exact le_rfl

theorem cap_bounds (x : ℤ) : base x ≤ cap x ∧ cap x ≤ 2 := by
  unfold base cap
  split
  · next h =>
    have hx : (0 : ℝ) ≤ x := by exact_mod_cast h
    exact ⟨sub_le_sub_left ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by nlinarith)) 2, sub_le_self _ (by positivity)⟩
  · norm_num

private theorem exact_recursion (y : ℝ) (hy : 0 ≤ y) :
    1 + ((2 - 4 / ((y + 1) * (y + 2))) + (2 - 4 / ((y + 2) * (y + 3))) +
      (2 - 4 / ((y + 3) * (y + 4)))) * (2 - 4 / ((y + 2) * (y + 3))) / 12 =
      2 - 4 / ((y + 2) * (y + 3)) := by
  field_simp
  ring

theorem base_recursion (x : ℤ) : atom x + (∑ m : Fin 3, base (offspring x m)) * base x / 12 =
    base x := by
  by_cases hx : 0 ≤ x
  · have h (a : ℤ) (ha : -1 ≤ a) : base a = 2 - 4 / (((a : ℝ) + 2) * (a + 3)) := by
      by_cases hb : 0 ≤ a
      · exact ite_eq_left hb
      · have : a = -1 := by omega
        norm_num [this, base]
    rw [Fin.sum_univ_three]
    simp only [offspring, Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [h _ (by omega), h _ (by omega), h _ (by omega), h x (by omega)]
    simp only [atom, ite_eq_left hx]
    push_cast
    convert exact_recursion (x : ℝ) (by exact_mod_cast hx) using 1
    ring
  · simp [atom, base, hx]

private theorem strict_recursion (y : ℝ) (hy : 0 ≤ y) :
    1 + 1 / (2 * (y + 2) ^ 4) +
      ((2 - 1 / (y + 1) ^ 2) + (2 - 1 / (y + 2) ^ 2) +
       (2 - 1 / (y + 3) ^ 2)) * (2 - 1 / (y + 2) ^ 2) / 12 ≤ 2 - 1 / (y + 2) ^ 2 := by
  apply sub_nonneg.mp
  field_simp
  ring_nf
  positivity

theorem cap_recursion (R : ℕ) (x : ℤ) :
    tilt R x + (∑ m : Fin 3, cap (offspring x m)) * cap x / 12 ≤ cap x := by
  by_cases hx : 0 ≤ x
  · have hy : (0 : ℝ) ≤ x := by exact_mod_cast hx
    have ht : tilt R x ≤ 1 + 1 / (2 * ((x : ℝ) + 2) ^ 4) := by
      rw [tilt, ite_eq_left hx]
      split
      · next h =>
        have h' : (x : ℝ) ≤ R := by exact_mod_cast h
        unfold weight
        gcongr
      · exact le_add_of_nonneg_right (by positivity)
    have h (a : ℤ) (ha : -1 ≤ a) : cap a ≤ 2 - 1 / ((a : ℝ) + 2) ^ 2 := by
      by_cases hb : 0 ≤ a
      · exact (ite_eq_left hb).le
      · have : a = -1 := by omega
        norm_num [this, cap]
    refine le_trans (add_le_add ht (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ =>
        h (offspring x i) (by unfold offspring; omega))
        ((base_nonneg x).trans (cap_bounds x).1)) (by norm_num))) ?_
    rw [Fin.sum_univ_three, cap, ite_eq_left hx]
    simp only [offspring, Fin.val_zero, Fin.val_one, Fin.val_two]
    push_cast
    convert strict_recursion (x : ℝ) hy using 1
    ring
  · simp [tilt, cap, hx]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
