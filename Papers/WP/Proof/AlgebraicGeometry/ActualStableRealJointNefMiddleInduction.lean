import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefShortStep5
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMiddleRows

/-! Apply strong induction from the finite list to both one-point realizations. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External WP.Analysis.DifferentialPolynomials
open OnePointTop OnePointTop.Progression

namespace Cutting

theorem all_of_middle {P : PsiTheory} (u : MiddleRows P 9) (g : ℕ) (hg : 2 ≤ g) :
    Valid P g := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    rcases lt_or_ge g 24 with hl|hu
    · exact valid_middle u g hg hl
    exact short_valid_large P g hu fun j hj ht => ih j ht hj

theorem nef_of_middle (h : HigherBoundary) (t : MiddleRows topologicalPsiTheory 9) :
    (∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g)) ∧
      ∀ g : ℕ, 2 ≤ g →
        ∃ N : OnePointNefRealization.{0} (actualPsiTheory (actual_boundary_from_three.mpr h)) g,
          N.realization = (commonGeometry h).toIntersectionRealization := by
  have base (g : ℕ) (hg : 3 ≤ g) (_ht : g < 30) : Valid topologicalPsiTheory g :=
    all_of_middle t g (by omega)
  exact ⟨classical_of_finite h base, fun _ => common_nef h base⟩

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
