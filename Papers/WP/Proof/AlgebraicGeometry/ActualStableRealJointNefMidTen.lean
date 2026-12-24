import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextValidG9
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMiddleInduction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidChecked

/-! Apply the diagonal comparison to all remaining genera above ten. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External WP.Analysis.DifferentialPolynomials
open OnePointTop OnePointTop.Progression

namespace Cutting

theorem valid_of_ten {P : PsiTheory} (t : Valid P 10) (g : ℕ) (hg : 2 ≤ g) :
    Valid P g := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    rcases lt_or_ge g 9 with hl|hu
    · exact valid_through_eight P g hg hl
    rcases hu.eq_or_lt with rfl|hu
    · exact genus9_valid P
    rcases (show 10 ≤ g by omega).eq_or_lt with rfl|hu
    · exact t
    rcases lt_or_ge g 24 with hl|hu
    · exact Mid.finite_step P g (by omega) hl fun j hj ht => ih j ht hj
    exact short_valid_large P g hu fun j hj ht => ih j ht hj

theorem nef_of_ten (h : HigherBoundary) (t : Valid topologicalPsiTheory 10) :
    (∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g)) ∧
      ∀ g : ℕ, 2 ≤ g →
        ∃ N : OnePointNefRealization.{0} (actualPsiTheory (actual_boundary_from_three.mpr h)) g,
          N.realization = (commonGeometry h).toIntersectionRealization := by
  have base (g : ℕ) (hg : 3 ≤ g) (_ht : g < 30) : Valid topologicalPsiTheory g :=
    valid_of_ten t g (by omega)
  exact ⟨classical_of_finite h base, fun _ => common_nef h base⟩

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
