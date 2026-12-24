import Papers.WP.Proof.AlgebraicGeometry.ActualReducedEtaleCharts
import Papers.WP.Proof.Geometry.GeometricNodalCurveFamilies
import Papers.WP.Proof.Geometry.Node.NodeCoordinateReduced

/-! The geometric nodality condition yields reducedness on the actual field curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry WP.Geometry

namespace WP.Geometry.Prestable

/-- The actual standard affine node over a field is a reduced noetherian scheme. -/
theorem actualNodeModel_reduced_noetherian (K : Type) [Field K] :
    AlgebraicGeometry.IsReduced (NodeModel K) ∧ IsLocallyNoetherian (NodeModel K) := by
  let : _root_.IsReduced (NodeAlgebra.CoordinateRing K) := NodeReduced.coordinateRing_reduced K
  exact ⟨inferInstance, inferInstance⟩

/-- Every stalk of the original field curve is reduced, via its specified
smooth open or common étale chart through the genuine affine node origin. -/
theorem atWorstNodal_isReduced {K : Type} [Field K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) (h : AtWorstNodal q) :
    AlgebraicGeometry.IsReduced X := by
  apply +allowSynthFailures @AlgebraicGeometry.isReduced_of_isReduced_stalk X
  intro x
  rcases h x with ⟨U, j, hj, u, hu, hs⟩ | hNode
  · subst x
    let : IsOpenImmersion j := hj
    let : SmoothOfRelativeDimension 1 (j ≫ q) := hs
    let : Smooth (j ≫ q) := SmoothOfRelativeDimension.smooth 1 (j ≫ q)
    let : AlgebraicGeometry.IsReduced U := actualSmooth_isReduced (j ≫ q)
    exact actualReducedStalk_of_flatChart j u
  · obtain ⟨c⟩ := hNode
    rw [← c.curve_point]
    let : Etale c.toCurve := c.curveEtale
    let : Etale c.toNode := c.nodeEtale
    let : AlgebraicGeometry.IsReduced (NodeModel K) := (actualNodeModel_reduced_noetherian K).1
    let : IsLocallyNoetherian (NodeModel K) := (actualNodeModel_reduced_noetherian K).2
    let : AlgebraicGeometry.IsReduced c.U := actualEtale_isReduced c.toNode
    exact actualReducedStalk_of_flatChart c.toCurve c.point

end WP.Geometry.Prestable
