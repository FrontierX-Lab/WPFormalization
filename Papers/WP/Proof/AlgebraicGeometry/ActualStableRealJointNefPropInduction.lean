import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropBounds

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

def upper (g : ℕ) : ℝ := if g = 2 then 1 / 3 else 0.24

def Valid (P : PsiTheory) (g : ℕ) := Box P g 2 (-0.10) (upper g)

variable (P : PsiTheory) {g : ℕ}

theorem prior_box (hg : 3 ≤ g)
    (h : ∀ i v : ℕ, 2 ≤ i → 2 ≤ v → i + v ≤ 3 * g - 1 →
      Box P g (i + v - 1) (-0.10) 0.24 →
      -0.10 * W P g (i + v - 1) ≤ G P g i v ∧
        G P g i v ≤ 0.24 * W P g (i + v - 1)) :
    Valid P g := by
  have hh (n : ℕ) : ∀ i v : ℕ, 2 ≤ i → 2 ≤ v → i + v + n = 3 * g - 1 →
      -0.10 * W P g (i + v - 1) ≤ G P g i v ∧
        G P g i v ≤ 0.24 * W P g (i + v - 1) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i v hi hv hn
      refine h i v hi hv (by omega) ?_
      intro j w hj hw ht
      exact ih (3 * g - 1 - (j + w)) (by omega) j w (by omega) hw (by omega)
  unfold Valid upper
  simp only [show g ≠ 2 by omega,ite_false]
  intro i v hi hv hn
  exact hh (3 * g - 1 - (i + v)) i v hi hv (by omega)

theorem all_genera
    (base : ∀ g, 2 ≤ g → g < 30 → Valid P g)
    (step : ∀ g, 30 ≤ g → (∀ j, 2 ≤ j → j < g → Valid P j) → Valid P g)
    (g : ℕ) (hg : 2 ≤ g) : Valid P g := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    rcases lt_or_ge g 30 with hl|hu
    · exact base g hg hl
    exact step g hu fun j hj ht => ih j ht hj

open WP.External WP.Analysis.DifferentialPolynomials

theorem original_of_valid
    (r : Nonempty (IntersectionRealization.{0} topologicalPsiTheory))
    (h : ∀ g, 2 ≤ g → Valid topologicalPsiTheory g) :
    ∀ Q : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} Q g) := by
  refine original_of_box r ?_
  intro g hg
  have hu := h g (by omega)
  unfold Valid upper at hu
  simp only [show g ≠ 2 by omega,ite_false] at hu
  exact fun i v hi hv ht => hu i v (by omega) hv ht

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
