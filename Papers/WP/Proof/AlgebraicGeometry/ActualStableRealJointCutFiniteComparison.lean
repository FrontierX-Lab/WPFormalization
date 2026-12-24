import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealPrimitiveBoundary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutExpansion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutFiniteLaw
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! A finite intersection identity for the positive volume test and the primitive boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

open WP.Analysis.DifferentialPolynomials

theorem positive_iff_finite : MassIdentity ↔ FiniteLaw :=
  positive_iff_recursion.trans finite_iff

theorem measured_iff_finite :
    (∀ (g n : ℕ) (L : Fin n → ℝ), WP.Stable g n → (∀ i, 0 ≤ L i) →
      (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L) ↔
      FiniteLaw ∧ ∀ g : ℕ, 2 ≤ g →
        ClosedFibre.pointedTotal g = (2 * (g : ℝ) - 2) * ClosedFibre.closedTotal g := by
  rw [full_iff_samples,finite_iff]

theorem primitive_of_finite (h : FiniteLaw) : Descendant.PrimitiveBoundary := by
  intro g m d hg hm hd _
  dsimp only
  rw [descendants_of_cut (finite_iff.mpr h) topologicalPsiTheory]
  apply Descendant.numerical_boundary topologicalPsiTheory g hg
  intro i hi
  rcases List.mem_cons.mp hi with rfl|h'
  · omega
  exact (hd _ h').1

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
