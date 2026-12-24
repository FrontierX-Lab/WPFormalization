import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextValidFive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefFiniteRows

/-! Feed each checked finite row into the common geometric realization. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External WP.Analysis.DifferentialPolynomials
open OnePointTop OnePointTop.Progression

namespace Cutting

def RowsFrom (P : PsiTheory) (m : ℕ) : Prop :=
  ∀ g, m ≤ g → g < 30 → ∀ i v, 2 ≤ i → i ≤ v → i + v ≤ 3 * g - 1 →
    -0.10 * Progression.W P g (i + v - 1) ≤ Progression.G P g i v ∧
      Progression.G P g i v ≤ 0.24 * Progression.W P g (i + v - 1)

theorem prepend_row {P : PsiTheory} {m : ℕ} (hm : 3 ≤ m)
    (u : Valid P m) (t : RowsFrom P (m + 1)) : RowsFrom P m := by
  intro g hg ht i v hi hv h
  rcases hg.eq_or_lt with he|hs
  · subst g
    unfold Valid upper at u
    rw [ite_eq_right (by omega : m ≠ 2)] at u
    exact u i v hi (by omega) h
  exact t g hs ht i v hi hv h

theorem finite_from_six {P : PsiTheory} (t : RowsFrom P 6) : FiniteRows P :=
  prepend_row (by decide : 3 ≤ 5) (five_valid P) t

theorem nef_from_six (h : HigherBoundary) (t : RowsFrom topologicalPsiTheory 6) :
    (∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g)) ∧
      ∀ g : ℕ, 2 ≤ g →
        ∃ N : OnePointNefRealization.{0} (actualPsiTheory (actual_boundary_from_three.mpr h)) g,
          N.realization = (commonGeometry h).toIntersectionRealization :=
  ⟨classical_of_five h (finite_from_six t),fun _ => common_of_five h (finite_from_six t)⟩

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
