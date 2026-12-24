import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropGenus

/-! Control the projected jets already from genus two. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

open WP.External WP.Analysis.DifferentialPolynomials

open Progression

variable (P : PsiTheory) {g N : ℕ} {w : ℕ → ℝ}

theorem mid_jetDB_middle (hg : 2 ≤ g) {i v : ℕ} (hi : 2 ≤ i) (hv : 2 ≤ v) :
    jetDB P g v i =
      ∑ h ∈ Finset.Icc 1 (g - 1), projectedB P h i * projectedD P (g - h) v := by
  unfold jetDB
  have hs : Finset.Icc 1 (g - 1) ⊆ Finset.range (g + 1) := by
    intro h hh
    simp only [Finset.mem_Icc, Finset.mem_range] at *
    omega
  rw [← Finset.sum_subset hs (f := fun h => projectedD P h v * projectedB P (g - h) i)
    (by
      intro h hh hn
      rw [Finset.mem_range] at hh
      rw [Finset.mem_Icc] at hn
      rcases show h = 0 ∨ h = g by omega with rfl | he
      · rw [projectedD_excess P (g := 0) (i := v) (by omega), zero_mul]
      rw [projectedB_excess P (g := g - h) (i := i) (by omega), mul_zero])]
  have hr (h : ℕ) (hh : h ∈ Finset.Icc 1 (g - 1)) : g - h ∈ Finset.Icc 1 (g - 1) := by
    simp only [Finset.mem_Icc] at *
    omega
  have he (h : ℕ) (hh : h ∈ Finset.Icc 1 (g - 1)) : g - (g - h) = h := by
    rw [Finset.mem_Icc] at hh
    omega
  refine Finset.sum_nbij' (fun h => g - h) (fun h => g - h) hr hr he he fun h hh => ?_
  rw [he h hh, mul_comm]

theorem mid_jetCC_middle (hg : 2 ≤ g) {i v : ℕ} (hi : 2 ≤ i) (hv : 2 ≤ v) :
    jetCC P g i v = ∑ h ∈ Finset.Icc 2 (g - 1),
      projectedC P (h - 1) i * projectedC P (g - h) v := by
  unfold jetCC
  have hs : Finset.Icc 1 (g - 2) ⊆ Finset.range g := by
    intro h hh
    simp only [Finset.mem_Icc, Finset.mem_range] at *
    omega
  rw [← Finset.sum_subset hs
    (f := fun h => projectedC P h i * projectedC P (g - 1 - h) v) (by
      intro h hh hn
      rw [Finset.mem_range] at hh
      rw [Finset.mem_Icc] at hn
      rcases show h = 0 ∨ h = g - 1 by omega with rfl | he
      · rw [projectedC_excess P (g := 0) (i := i) (by omega), zero_mul]
      rw [projectedC_excess P (g := g - 1 - h) (i := v) (by omega), mul_zero])]
  refine Finset.sum_nbij' (fun h => h + 1) (fun h => h - 1) ?_ ?_ ?_ ?_ ?_
  all_goals
    intro h hh
    simp only [Finset.mem_Icc] at *
  · omega
  · omega
  · omega
  · omega
  rw [Nat.add_sub_cancel, show g - (h + 1) = g - 1 - h by omega]

theorem mid_crossDB_expand (hg : 2 ≤ g) (N : ℕ) (w : ℕ → ℝ) :
    crossDB P g N w = ∑ h ∈ Finset.Icc 1 (g - 1),
      crossDiag N w (projectedB P h) (projectedD P (g - h)) := by
  unfold crossDB crossDiag
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  rw [mid_jetDB_middle P hg hi.1 (by omega : 2 ≤ N - i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem mid_crossCC_expand (hg : 2 ≤ g) (N : ℕ) (w : ℕ → ℝ) :
    crossCC P g N w = ∑ h ∈ Finset.Icc 2 (g - 1),
      crossDiag N w (projectedC P (h - 1)) (projectedC P (g - h)) := by
  unfold crossCC crossDiag
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  rw [mid_jetCC_middle P hg hi.1 (by omega : 2 ≤ N - i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem mid_crossDB_bounds (hg : 2 ≤ g) (hw : CrossWeight N w) :
    -12 * crossBMass g N w (projectedB P) ≤ crossDB P g N w ∧
      crossDB P g N w ≤ 24 * crossBMass g N w (projectedB P) := by
  rw [mid_crossDB_expand P hg]
  simp only [crossBMass, crossDiag, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun i hi => ?_
    have hp := mul_nonneg (hw i hi).1 (projectedB_nonneg P h i)
    rw [Finset.mem_Icc] at hi
    have hx := mul_le_mul_of_nonneg_left (projectedD_lower P (g - h) (N - i) (by omega)) hp
    exact le_trans (le_of_eq (by ring)) hx
  refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun i hi => ?_
  have hp := mul_nonneg (hw i hi).1 (projectedB_nonneg P h i)
  rw [Finset.mem_Icc] at hi
  have hx := mul_le_mul_of_nonneg_left (projectedD_upper P (g - h) (N - i) (by omega)) hp
  exact hx.trans (le_of_eq (by ring))

theorem mid_crossCC_bounds (hg : 2 ≤ g) (hw : CrossWeight N w) (hc : CrossC P g) :
    0 ≤ crossCC P g N w ∧
      crossCC P g N w ≤ (16 / 3) ^ 2 * crossWMass g N w (Progression.W P) := by
  rw [mid_crossCC_expand P hg]
  simp only [crossWMass, crossDiag, Finset.mul_sum]
  constructor
  · refine Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun i hi => ?_
    have hp := (hw i hi).1
    rw [Finset.mem_Icc] at hi
    exact mul_nonneg (mul_nonneg hp (projectedC_nonneg P _ i hi.1))
      (projectedC_nonneg P _ _ (by omega))
  refine Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun i hi => ?_
  have hp := (hw i hi).1
  rw [Finset.mem_Icc] at hi hh
  obtain ⟨ha, hu⟩ := hc (h - 1) (by omega) (by omega) i hi.1
  obtain ⟨hb, hv⟩ := hc (g - h) (by omega) (by omega) (N - i) (by omega)
  rw [show h - 1 + 1 = h by omega] at hu
  rw [show g - h + 1 = g + 1 - h by omega] at hv
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hu hv hb (ha.trans hu)) hp).trans
    (le_of_eq (by ring))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
