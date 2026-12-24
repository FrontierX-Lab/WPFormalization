import Papers.WP.Proof.AlgebraicGeometry.RelativeNodalChartRationalFieldPullback

/-! The actual changed-field node chart is residue preserving at its rational lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)} {x : X}

/-- Pullback to the actual chart residue field gives a node chart with both original étale legs inducing residue-field isomorphisms. -/
theorem nodeNeighbourhood_residueFieldPullback_residuePreserving (c : NodeNeighbourhood q x) :
    let _L := c.U.residueField c.point
    let a := Spec.map (CommRingCat.ofHom (nodeChartResidueGround c))
    let Y := pullback q a
    let g := pullback.fst q a
    let p := pullback.snd q a
    ∃ y : Y, g y = x ∧ ∃ d : NodeNeighbourhood p y,
      Function.Surjective (ResidueField.map (d.toCurve.stalkMap d.point).hom) ∧
        Function.Surjective (ResidueField.map (d.toNode.stalkMap d.point).hom) := by
  intro L a Y g p
  obtain ⟨y, hy, d, r, hpoint, hground⟩ := nodeNeighbourhood_residueFieldPullback_rational c
  have hCurve := rationalPoint_residueMap_surjective d.toCurve p r hground
  have hNodeGround : r ≫ (d.toNode ≫ nodeGround L) = 𝟙 (Spec L) := by rw [← d.ground_square]; exact hground
  have hNode := rationalPoint_residueMap_surjective d.toNode (nodeGround L) r hNodeGround
  exact ⟨y, hy, d,
    Eq.ndrec (motive := fun u : d.U => Function.Surjective (ResidueField.map (d.toCurve.stalkMap u).hom)) hCurve hpoint,
    Eq.ndrec (motive := fun u : d.U => Function.Surjective (ResidueField.map (d.toNode.stalkMap u).hom)) hNode hpoint⟩

end WP.AlgebraicGeometry
