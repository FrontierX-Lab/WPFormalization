import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ProjectedNetworkInteriorGerms
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ProjectedNetworkVertexSupport

/-! The verified original vertex and edge surface charts assemble their
actual dart ribbons into the required collared regular neighborhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.External.ShortRegularNeighborhoodGeometry WP.V5.Stage1.SupportRelativeCandidate

/-- The original geodesic ribbon can be narrowed arbitrarily without
changing its marked rails. Its literal ambient frontier uses one common
positive level on every original dart. -/
theorem exists_actual_geodesic_neighborhood_marked_rails_with_vertex_angles
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (hN : ProjectedGeodesicEdges Γ N) :
    ∃ (angle : ∀ p : OrbitSurface Γ, DartAt N p → ℝ) (R : NetworkRotation N)
      (C : ActualNetworkVertexRails N R angle) (G : ActualNetworkEdgeRails C)
      (ε : ℝ) (hε : 0 < ε)
      (hWidth : ∀ (d : NetworkDart N) (s : I) (r : ℝ), |r| < ε →
        ‖originalLiftedDartRail G d (s.val,r)‖ < 1),
      (∀ e : N.Edge,
        let V := C _ (N.start_vertex e)
        ∃ hAB : klein V.center ≠ klein (V.lift (G e).initial (N.finish e-N.start e)),
          (G e).frame = kleinOrientedEdgeFrame (klein V.center)
            (klein (V.lift (G e).initial (N.finish e-N.start e))) hAB) ∧
      (∃ h : ∀ p, Injective (angle p), R = networkAngularRotation N angle h ∧
        ∀ p ∈ N.vertices, ParametrizedVertexAngles N p (angle p)) ∧
      ∀ (U : Set (OrbitSurface Γ)), IsOpen U → N.support ⊆ U →
        ∀ κ : ℝ, 0 < κ →
          ∃ (D : NeighborhoodData N) (r : I), D.region ⊆ U ∧ NeighborhoodSpineCollars D ∧
            0 < r.val ∧ r.val < κ ∧
            frontier D.region = ⋃ d : NetworkDart N,
              range (fun s : I => projectedNetworkDartRail G ε hε hWidth d (s,r)) ∧
            MarkedDartFrontierAt D R (projectedNetworkDartRail G ε hε hWidth) r := by
  classical
  obtain ⟨angle,hAngle,hVertex,_,_⟩ := exists_parametrized_actual_angular_rotation N hN
  let R := networkAngularRotation N angle hAngle
  let C : ActualNetworkVertexRails N R angle := fun p hp =>
    Classical.choice (exists_actual_vertex_rail_chart N angle hAngle p hp (hVertex p hp))
  let hG (e : N.Edge) := exists_actual_marked_edge_rails_with_affine_frame (R := R) e _ _
    (C _ (N.start_vertex e)) (C _ (N.finish_vertex e))
  let G : ActualNetworkEdgeRails C := fun e => (hG e).choose
  obtain ⟨ε,hε,hWidth⟩ := exists_projected_network_dart_rail_width G
  let F := projectedNetworkDartRail G ε hε hWidth
  have hLocal (x : OrbitSurface Γ) (hx : x ∈ N.support) :
      LocalDartRibbonAt N R F x ∧ DartRibbonCoversAt N F x := by
    by_cases hVert : x ∈ N.vertices
    · exact projectedNetworkDartRail_vertex_support G ε hε hWidth x hVert
    · obtain ⟨e,⟨t,ht,rfl⟩⟩ := mem_iUnion.mp hx
      have ht₀ : N.start e < t := by
        refine lt_of_le_of_ne ht.1 ?_
        intro he
        exact hVert (he ▸ N.start_vertex e)
      have ht₁ : t < N.finish e := by
        refine lt_of_le_of_ne ht.2 ?_
        intro he
        exact hVert (he.symm ▸ N.finish_vertex e)
      exact projectedNetworkDartRail_interior_support G ε hε hWidth e t ⟨ht₀,ht₁⟩
  refine ⟨angle,R,C,G,ε,hε,hWidth,fun e => (hG e).choose_spec,⟨hAngle,rfl,hVertex⟩,?_⟩
  intro U hU hNU κ hκ
  exact collared_neighborhood_of_eventual_local_dart_ribbons_with_marking N R F
    (projectedNetworkDartRail_eventually_glues G ε hε hWidth)
    (projectedNetworkDartRail_floor G ε hε hWidth) U hU hNU
    (fun x hx => (hLocal x hx).1) (fun x hx => (hLocal x hx).2) κ hκ

/-- The original geodesic ribbon can be narrowed arbitrarily without
changing its marked rails. Its literal ambient frontier uses one common
positive level on every original dart. -/
theorem exists_actual_geodesic_neighborhood_marked_rails
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (hN : ProjectedGeodesicEdges Γ N) :
    ∃ (angle : ∀ p : OrbitSurface Γ, DartAt N p → ℝ) (R : NetworkRotation N)
      (C : ActualNetworkVertexRails N R angle) (G : ActualNetworkEdgeRails C)
      (ε : ℝ) (hε : 0 < ε)
      (hWidth : ∀ (d : NetworkDart N) (s : I) (r : ℝ), |r| < ε →
        ‖originalLiftedDartRail G d (s.val,r)‖ < 1),
      (∀ e : N.Edge,
        let V := C _ (N.start_vertex e)
        ∃ hAB : klein V.center ≠ klein (V.lift (G e).initial (N.finish e-N.start e)),
          (G e).frame = kleinOrientedEdgeFrame (klein V.center)
            (klein (V.lift (G e).initial (N.finish e-N.start e))) hAB) ∧
      (∃ h : ∀ p, Injective (angle p), R = networkAngularRotation N angle h) ∧
      ∀ (U : Set (OrbitSurface Γ)), IsOpen U → N.support ⊆ U →
        ∀ κ : ℝ, 0 < κ →
          ∃ (D : NeighborhoodData N) (r : I), D.region ⊆ U ∧ NeighborhoodSpineCollars D ∧
            0 < r.val ∧ r.val < κ ∧
            frontier D.region = ⋃ d : NetworkDart N,
              range (fun s : I => projectedNetworkDartRail G ε hε hWidth d (s,r)) ∧
            MarkedDartFrontierAt D R (projectedNetworkDartRail G ε hε hWidth) r := by
  obtain ⟨angle,R,C,G,ε,hε,hWidth,hFrame,⟨h,hR,_⟩,hCut⟩ :=
    exists_actual_geodesic_neighborhood_marked_rails_with_vertex_angles Γ N hN
  exact ⟨angle,R,C,G,ε,hε,hWidth,hFrame,⟨h,hR⟩,hCut⟩

/-- The original geodesic ribbon can be narrowed arbitrarily without
changing its marked rails. Its literal ambient frontier uses one common
positive level on every original dart. -/
theorem exists_actual_geodesic_neighborhood_rails
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (hN : ProjectedGeodesicEdges Γ N) :
    ∃ (angle : ∀ p : OrbitSurface Γ, DartAt N p → ℝ) (R : NetworkRotation N)
      (C : ActualNetworkVertexRails N R angle) (G : ActualNetworkEdgeRails C)
      (ε : ℝ) (hε : 0 < ε)
      (hWidth : ∀ (d : NetworkDart N) (s : I) (r : ℝ), |r| < ε →
        ‖originalLiftedDartRail G d (s.val,r)‖ < 1),
      (∀ e : N.Edge,
        let V := C _ (N.start_vertex e)
        ∃ hAB : klein V.center ≠ klein (V.lift (G e).initial (N.finish e-N.start e)),
          (G e).frame = kleinOrientedEdgeFrame (klein V.center)
            (klein (V.lift (G e).initial (N.finish e-N.start e))) hAB) ∧
      ∀ (U : Set (OrbitSurface Γ)), IsOpen U → N.support ⊆ U →
        ∀ κ : ℝ, 0 < κ →
          ∃ (D : NeighborhoodData N) (r : I), D.region ⊆ U ∧ NeighborhoodSpineCollars D ∧
            0 < r.val ∧ r.val < κ ∧
            frontier D.region = ⋃ d : NetworkDart N,
              range (fun s : I => projectedNetworkDartRail G ε hε hWidth d (s,r)) := by
  obtain ⟨angle,R,C,G,ε,hε,hWidth,hFrame,_,hD⟩ :=
    exists_actual_geodesic_neighborhood_marked_rails Γ N hN
  refine ⟨angle,R,C,G,ε,hε,hWidth,hFrame,?_⟩
  intro U hU hNU κ hκ
  obtain ⟨D,r,hDU,hC,hr,hrκ,hFront,_⟩ := hD U hU hNU κ hκ
  exact ⟨D,r,hDU,hC,hr,hrκ,hFront⟩

/-- Every original finite embedded geodesic graph has the required
closed regular neighborhood and actual spine collars in any prescribed
ambient open set containing that graph. -/
theorem actual_geodesic_collared_small_regular_neighborhood :
    GeodesicCollaredSmallRegularNeighborhoodTarget := by
  intro Γ _ _ N hN U hU hNU
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := exists_actual_geodesic_neighborhood_rails Γ N hN
  obtain ⟨D,_,hDU,hC,_,_,_⟩ := h U hU hNU 1 one_pos
  exact ⟨D,hDU,hC⟩

end WP.V5.Stage1.GeodesicNeighborhood
