import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPrimitive

/-! An equivalent sparse criterion for the original boundary relation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.Analysis.DifferentialPolynomials WP.V5.GenuineChildCut WP.External

def Tests : Prop := ∀ g, 3 ≤ g → Samples topologicalPsiTheory g

theorem geometric_of_samples (H : Tests) : geometricPsi = topologicalPsiTheory.psi := by
  funext g d
  by_cases h : 3 ≤ g
  · exact sparse_psi h (H g h) d
  rcases (show g = 2 ∨ g < 2 by omega) with rfl|hlt
  · exact Descendant.agree_two OnePoint.actual_seed d
  exact Descendant.lower_two g hlt d

theorem primitive_iff : Descendant.PrimitiveBoundary ↔ Tests := by
  constructor
  · intro h g _ d _ _ _ _ _
    unfold geometricKappaSum
    rw [geometricPsi_compare topologicalPsiTheory h]
    rfl
  intro h g m d hg hm hd _
  dsimp only
  rw [geometric_of_samples h]
  apply Descendant.numerical_boundary topologicalPsiTheory g hg
  intro i hi
  rcases List.mem_cons.mp hi with rfl|h'
  · omega
  exact (hd _ h').1

theorem higher_iff : Cutting.HigherBoundary ↔ Tests :=
  Cutting.actual_boundary_from_three.symm.trans primitive_iff

theorem measured_iff :
    (∀ (g n : ℕ) (L : Fin n → ℝ), WP.Stable g n → (∀ i, 0 ≤ L i) →
      (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L) ↔ Tests :=
  Cutting.actual_measured_from_three.trans higher_iff

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
