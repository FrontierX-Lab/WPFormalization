import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVEndpoint
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossGreen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossJets

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

open Progression

variable (P : PsiTheory) {g N : ℕ} {w : ℕ → ℝ}

theorem crossDB_bounds (hg : 30 ≤ g) (hw : CrossWeight N w) :
    -12 * crossBMass g N w (projectedB P) ≤ crossDB P g N w ∧
      crossDB P g N w ≤ 24 * crossBMass g N w (projectedB P) := by
  rw [crossDB_expand P hg]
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

theorem crossCC_bounds (hg : 30 ≤ g) (hw : CrossWeight N w) (hc : CrossC P g) :
    0 ≤ crossCC P g N w ∧
      crossCC P g N w ≤ (16 / 3) ^ 2 * crossWMass g N w (Progression.W P) := by
  rw [crossCC_expand P hg]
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

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
