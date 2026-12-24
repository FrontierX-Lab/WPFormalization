import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextOrdinary

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

def childSlope (d : ℕ) (W : ℕ → ℝ) (m : ℕ) :=
  ratioWeight (2 * (d : ℝ) + 1) m * W (m + 1) +
    (2 * (d : ℝ) - 2 - 4 * m) * shiftedRow (forwardRow W) m

theorem slope_eq_numerator (d : ℕ) (W : ℕ → ℝ) (m : ℕ) :
    orderNumerator d W m = childSlope d W m + W m := by
  rw [numerator_formula, childSlope]
  ring

theorem order_of_child_slopes (P : PsiTheory) {g : ℕ} (hg : 4 ≤ g)
    (h₁ : let W := scaledChild P g []
          ∀ i : ℕ, i + 6 ≤ 3 * g - 2 → W (i + 2) * W i ≤ W (i + 1) ^ 2)
    (h₂ : let d := 3 * g - 2
          let W := scaledChild P g []
          ∀ i : ℕ, i + 6 ≤ d → 2 * i + 1 < d →
            childSlope d W (i + 1) * W i ≤ childSlope d W i * W (i + 1)) :
    AdjacentChildOrder P g := by
  intro i hi
  rcases le_or_gt (3 * g - 2) (2 * i + 1) with h|h
  · exact late_order (by omega) h (fun j hj => scaledChild_pos P (by omega) (by omega))
      (fun j hj => h₁ j (by omega))
  rw [slope_eq_numerator, slope_eq_numerator]
  linarith only [h₂ i hi h]

theorem original_of_child_slopes
    (R : Nonempty (IntersectionRealization.{0} topologicalPsiTheory))
    (h₁ : ∀ g : ℕ, 4 ≤ g → let W := scaledChild topologicalPsiTheory g []
          ∀ i : ℕ, i + 6 ≤ 3 * g - 2 → W (i + 2) * W i ≤ W (i + 1) ^ 2)
    (h₂ : ∀ g : ℕ, 4 ≤ g → let d := 3 * g - 2
          let W := scaledChild topologicalPsiTheory g []
          ∀ i : ℕ, i + 6 ≤ d → 2 * i + 1 < d →
            childSlope d W (i + 1) * W i ≤ childSlope d W i * W (i + 1)) :
    ∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g) :=
  original_of_order R (fun g hg =>
    order_of_child_slopes topologicalPsiTheory hg (h₁ g hg) (h₂ g hg))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
