import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginHorizontalCore
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginUniformRedLeaf

/-! The original retained core has a uniform net of its actual ordinary
unit-horocycle leaf representatives from the same finite contour. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open Common FirstCut CyclicReroot WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- A uniform bound on the original retained core, in terms of the same
angle cutoff and extreme branch length used by the actual contour
coupling. All centers are actual ordinary labelled leaves. -/
theorem finiteOrigin_core_leaf_representatives_net_of_open_windows
    (F : ClassicalFiniteGeometrySource) (f : StrictFiniteTree 0 → ContourCornerTag → ℝ)
    (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves) (hZero : f t none = 0)
    (ε : ℝ) (hε : 0 < ε)
    (hAngles : ∀ (v : Vertex (.inl t.val)) (ab : ℝ × ℝ), vertexAngles (.inl t.val) v = some ab →
      ε ≤ ab.1 ∧ ε ≤ ab.2 ∧ ε ≤ Real.pi-(ab.1+ab.2)) :
    let R := F.realize t
    let D := (finiteContourOppositeVisits t.val).length
    let x := liftContourAbscissas (finiteOriginIndexedVisitPhase f t)
    letI : DiscreteTopology R.cusps.lift.group := R.cusps.discrete
    let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection R.cusps.lift.group
    let N := (t.val.1.numLeaves:ℝ)
    let E := (2*(maxExtremeBranchLength (decode t.val.1 t.val.2):ℝ)+6)*(2*Real.log (Real.pi/ε))+1
    x D = 1 →
    (∀ i : Fin D, let q := finiteOppositeVisitAt t.val i
      ∃ (v w : Vertex (.inl t.val)) (δ : R.cusps.lift.group),
        v.val = tagParent q.1 ∧ w.val = some q.1 ∧
        AdjacentSides (.inl t.val) v (tagParentSide q.1) w 0 ∧
        finiteOriginOpenVisitOccupied t R v w 1 δ (x i.val) (x (i.val+1))) →
    ∀ z : ℍ, finiteOriginUnitCuspDepth F t z = 0 →
      ∃ j : Fin (t.val.1.numLeaves+1),
        dist (π z) (π (finiteLeafHorocycleRepresentative t (finitePhysicalLeafAddressAt t j))) ≤
          2*(2*Real.log N+10+Real.log (2*Real.pi*N))+E := by
  intro R D x π N E hOne hVisit z hz
  let P := finiteOriginUnitFrame t R
  let : DiscreteTopology R.cusps.lift.group := R.cusps.discrete
  obtain ⟨b,hb,hHeight,hDist⟩ := finiteOrigin_actual_core_reaches_red F t z hz
  obtain ⟨j,hNear⟩ := finiteOrigin_closed_red_point_near_labelled_leaf F f t hN hZero ε hε hAngles
    b hb hHeight hOne hVisit
  have hDepth := finiteOrigin_unit_cusp_depth_le_add_projection_dist F t z (P • b)
  change finiteOriginUnitCuspDepth F t (P • b) ≤ finiteOriginUnitCuspDepth F t z + dist (π z) (π (P • b)) at hDepth
  rw [hz,zero_add] at hDepth
  let a := finiteLeafHorocycleRepresentative t (finitePhysicalLeafAddressAt t j)
  refine ⟨j,?_⟩
  exact (dist_triangle (π z) (π (P • b)) (π a)).trans (by linarith only [hNear,hDepth,hDist])

end WP.V5.Brownian.BC
