import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextValidFour
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCommonNef

/-! Only the ordered indices in genera five through twenty-nine remain in the finite bound. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External WP.Analysis.DifferentialPolynomials
open OnePointTop OnePointTop.Progression

namespace Cutting

def FiniteRows (P : PsiTheory) : Prop :=
  ∀ g, 5 ≤ g → g < 30 → ∀ i v, 2 ≤ i → i ≤ v → i + v ≤ 3 * g - 1 →
    -0.10 * Progression.W P g (i + v - 1) ≤ Progression.G P g i v ∧
      Progression.G P g i v ≤ 0.24 * Progression.W P g (i + v - 1)

theorem rows_of_five {P : PsiTheory} (t : FiniteRows P) (g : ℕ) (hg : 3 ≤ g) (ht : g < 30) :
    Valid P g := by
  rcases hg.eq_or_lt with rfl|hs
  · exact three_valid _
  rcases (show 4 ≤ g by omega).eq_or_lt with rfl|hu
  · exact four_valid _
  unfold Valid upper
  rw [ite_eq_right (by omega : g ≠ 2)]
  intro i v hi hv he
  rcases le_total i v with h|h
  · exact t g hu ht i v hi h he
  rw [G_symm,add_comm i v]
  exact t g hu ht v i hv h (by omega)

theorem classical_of_five (h : HigherBoundary) (t : FiniteRows topologicalPsiTheory) :
    ∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g) :=
  classical_of_finite h (rows_of_five t)

theorem common_of_five (h : HigherBoundary) (t : FiniteRows topologicalPsiTheory)
    {g : ℕ} (hg : 2 ≤ g) :
    ∃ N : OnePointNefRealization.{0} (actualPsiTheory (actual_boundary_from_three.mpr h)) g,
      N.realization = (commonGeometry h).toIntersectionRealization :=
  common_nef h (rows_of_five t) hg

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
