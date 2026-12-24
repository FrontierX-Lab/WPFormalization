import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedCurveComponentNormalizationCoproduct

/-! A nonempty reduced Noetherian nodal curve has dimension one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- An actual closed irreducible component supplies the lower dimension bound on the
same nodal scheme. -/
theorem actualNonemptyReducedNodalCurve_dimension_eq_one
    {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsNoetherian X] [IsReduced X]
    [Nonempty X] (q : X ⟶ Spec (CommRingCat.of K)) (hNodal : AtWorstNodal q) :
    topologicalKrullDim X = 1 := by
  let x : X := Classical.choice inferInstance
  let Z : IrreducibleComponent X :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  let i := actualReducedCurveComponentι Z
  have hi : Set.range i = Z.val := by
    change Set.range (actualReducedCurveComponentι Z) = _
    rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    rfl
  let _ : IsReduced (actualReducedCurveComponent Z) :=
    vanishingIdeal_subscheme_isReduced ⟨Z.val, isClosed_of_mem_irreducibleComponents _ Z.property⟩
  have hZ := actualNodal_closedComponent_dimension_eq_one q hNodal i (hi.symm ▸ Z.property)
  exact le_antisymm (WP.AlgebraicGeometry.actualNodalCurve_dimensionLeOne q hNodal)
    (hZ.ge.trans i.isClosedEmbedding.isInducing.topologicalKrullDim_le)

end WP.AlgebraicGeometry.MarkedCurves
