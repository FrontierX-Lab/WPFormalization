import Papers.WP.Proof.Geometry.GeometricNodalCurveFamilies
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The original common node neighbourhood restricts to the chosen point of an étale source chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.Geometry.Prestable

/-- Pulling back the actual nodal neighbourhood to an étale source chart preserves the chosen point
on that chart, the original node origin, and the ground square. -/
theorem nodeNeighbourhood_etalePreimage {K : Type} [Field K] {X Y : Scheme}
    (e : X ⟶ Y) [Etale e] (q : Y ⟶ Spec (CommRingCat.of K))
    (r : X ⟶ Spec (CommRingCat.of K)) (hr : e ≫ q = r) (x : X)
    (c : NodeNeighbourhood q (e x)) : Nonempty (NodeNeighbourhood r x) := by
  let : Etale c.toCurve := c.curveEtale
  let : Etale c.toNode := c.nodeEtale
  obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := e) (g := c.toCurve) x c.point c.curve_point.symm
  exact ⟨{
    U := pullback e c.toCurve
    toCurve := pullback.fst _ _
    toNode := pullback.snd _ _ ≫ c.toNode
    point := z
    curve_point := hz
    origin_point := by rw [Scheme.Hom.comp_apply, hz', c.origin_point]
    ground_square := by rw [← hr, ← Category.assoc, pullback.condition, Category.assoc,
      c.ground_square, Category.assoc]
  }⟩

end WP.Geometry.Prestable
