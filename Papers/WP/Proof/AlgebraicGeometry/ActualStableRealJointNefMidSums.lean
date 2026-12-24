import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidProduct
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidUpper

/-! Use the rational majorants for the two ordered diagonal sums. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

open WP.External WP.Analysis.DifferentialPolynomials

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem bm_bound {g N m : ℕ} {v : ℕ → ℝ} {B : ℕ → ℕ → ℝ}
    (he : N + m = 3 * g - 1) (hv : CrossWeight N v) (hb : CrossB Bessel.T B g) :
    crossBMass g N v B ≤ (bm g N : ℝ) * ρ ^ m := by
  unfold crossBMass crossDiag bm
  rw [Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun h hh => ?_
  rw [Rat.cast_sum, Finset.sum_mul]
  rw [Finset.mem_Icc] at hh
  refine Finset.sum_le_sum fun i hi => ?_
  have hp := Finset.mem_Icc.mp hi
  have hx := hb h hh.1 (by omega)
  have hy := hb (g - h) (by omega) (by omega)
  have hi' : 2 ≤ N - i + 1 := by omega
  refine product_bound hv hi (hx i hp.1).1 (hy _ hi').1
    (b_bound h i hh.1 hp.1 _ hx) (b_bound _ _ (by omega) hi' _ hy) ?_
  by_cases h₁ : i ≤ 3 * h
  · by_cases h₂ : N - i + 1 ≤ 3 * (g - h)
    · exact Or.inr (Or.inr (by omega))
    exact Or.inr (Or.inl (by rw [b, ite_eq_right h₂]))
  exact Or.inl (by rw [b, ite_eq_right h₁])

theorem wm_bound {g N m : ℕ} {v : ℕ → ℝ} {W : ℕ → ℕ → ℝ}
    (he : N + m = 3 * g - 1) (hv : CrossWeight N v) (hw : CrossW Bessel.T W g) :
    crossWMass g N v W ≤ (wm g N : ℝ) * ρ ^ m := by
  unfold crossWMass crossDiag wm
  rw [Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun h hh => ?_
  rw [Rat.cast_sum, Finset.sum_mul]
  rw [Finset.mem_Icc] at hh
  refine Finset.sum_le_sum fun i hi => ?_
  have hp := Finset.mem_Icc.mp hi
  have hx := hw h hh.1 (by omega)
  have hy := hw (g + 1 - h) (by omega) (by omega)
  have hi' : 2 ≤ N - i := by omega
  refine product_bound hv hi (hx i hp.1).1 (hy _ hi').1
    (w_bound h i hh.1 hp.1 _ hx) (w_bound _ _ (by omega) hi' _ hy) ?_
  by_cases h₁ : i ≤ 3 * h - 2
  · by_cases h₂ : N - i ≤ 3 * (g + 1 - h) - 2
    · exact Or.inr (Or.inr (by omega))
    exact Or.inr (Or.inl (by rw [w, ite_eq_right h₂]))
  exact Or.inl (by rw [w, ite_eq_right h₁])

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
