import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefShortStep3

/-! Expand the weighted jet sums and bound them using the projected rows. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

open Progression

variable (P : PsiTheory) {g N : ℕ} {w : ℕ → ℝ}

theorem short_crossDB_expand (hg : 24 ≤ g) (N : ℕ) (w : ℕ → ℝ) :
    crossDB P g N w = ∑ h ∈ Finset.Icc 1 (g - 1),
      crossDiag N w (projectedB P h) (projectedD P (g - h)) := by
  unfold crossDB crossDiag
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  rw [short_jetDB_middle P hg hi.1 (by omega : 2 ≤ N - i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem short_crossCC_expand (hg : 24 ≤ g) (N : ℕ) (w : ℕ → ℝ) :
    crossCC P g N w = ∑ h ∈ Finset.Icc 2 (g - 1),
      crossDiag N w (projectedC P (h - 1)) (projectedC P (g - h)) := by
  unfold crossCC crossDiag
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  rw [short_jetCC_middle P hg hi.1 (by omega : 2 ≤ N - i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem short_crossDB_bounds (hg : 24 ≤ g) (hw : CrossWeight N w) :
    -12 * crossBMass g N w (projectedB P) ≤ crossDB P g N w ∧
      crossDB P g N w ≤ 24 * crossBMass g N w (projectedB P) := by
  rw [short_crossDB_expand P hg]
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

theorem short_crossCC_bounds (hg : 24 ≤ g) (hw : CrossWeight N w) (hc : CrossC P g) :
    0 ≤ crossCC P g N w ∧
      crossCC P g N w ≤ (16 / 3) ^ 2 * crossWMass g N w (Progression.W P) := by
  rw [short_crossCC_expand P hg]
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

theorem short_cross_shape_nonneg {T : ℝ → ℕ → ℝ} (L : CrossModel T)
    {g m : ℕ} (hg : 24 ≤ g) (hm : m ≤ 3 * g - 5) : 0 ≤ crossShape T g m := by
  have h₀ : (24 : ℝ) ≤ g := by exact_mod_cast hg
  have h₁ : (m : ℝ) + 5 ≤ 3 * g := by exact_mod_cast (show m + 5 ≤ 3 * g by omega)
  refine mul_nonneg ?_ (L.nonneg (by unfold crossTarget; linarith) m)
  exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < 3 * (g : ℝ) - 147 / 40)).mpr
    (by linarith))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
