import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.PrimitiveStabilizer
import Papers.WP.Proof.Geometry.ActualNativePlaneConvexity.NativeCatalogue
import Papers.WP.Proof.Geometry.ActualNativeFaceMetric.NativeOrbit
import Papers.WP.Proof.Geometry.ActualNativeFaces.Models

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical Pointwise
namespace WP.V5.Stage1.CyclicFaces
open Set _root_.Topology
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open StrongTrace NativeFaces NativeFaceMetric NativeFaceConvex

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- The source-exact cylindrical alternative gives the actual full-K
preimage-component stabilizer as a genuine cyclic subgroup, including the
possibly trivial case. Neither parabolic type nor width is inferred here. -/
theorem actual_cylindrical_region_stabilizer_eq_zpowers
    (C : Set (Q).model.surface.Point)
    (hC : IsBoundaryFillingCylinder (Q).model (Q).boundary C ∨ IsCuspFillingCylinder (Q).model C)
    (x : ℍ) (hx : OrbitSurface.projection K x ∈ J '' C) :
    ∃ g : K, MulAction.stabilizer K
      (connectedComponentIn (OrbitSurface.projection K ⁻¹' (J '' C)) x) = Subgroup.zpowers g := by
  let eJ := (actual_full_orbit_isometry B hc l s z hz N hN hNon).isEmbedding.homeomorphImage C
  rcases hC with ⟨j,e,_hphysical⟩ | ⟨⟨e⟩,_hproper⟩
  · exact connected_stabilizer_eq_zpowers_of_boundary_cylinder K (J '' C) (e.trans eJ) x hx
  · exact connected_stabilizer_eq_zpowers_of_cylinder K (J '' C) (e.trans eJ) x hx

/-- Same statement on the literal actual native graph-complement face.
The original classification branch is normal geometric data, not a
cyclic-generator assumption. -/
theorem actual_cylindrical_face_stabilizer_eq_zpowers
    (c : graphFaces B hc l s z hz N hN hNon)
    (hC : IsBoundaryFillingCylinder (Q).model (Q).boundary
        (graphFaceRegion B hc l s z hz N hN hNon c) ∨
      IsCuspFillingCylinder (Q).model (graphFaceRegion B hc l s z hz N hN hNon c))
    (x : ℍ) (hx : OrbitSurface.projection K x ∈ J '' (graphFaceRegion B hc l s z hz N hN hNon c)) :
    ∃ g : K, MulAction.stabilizer K
      (connectedComponentIn (OrbitSurface.projection K ⁻¹'
        (J '' graphFaceRegion B hc l s z hz N hN hNon c)) x) = Subgroup.zpowers g :=
  actual_cylindrical_region_stabilizer_eq_zpowers B hc l s z hz N hN hNon _ hC x hx

/-- Original actual native physical periods agree with the SAME full-K
primitive class period, before any cyclic model is chosen. -/
theorem actual_native_full_class_period (beta : (Q).model.curves.Primitive) :
    (Q).model.curves.length beta = Classes.length K beta.down := by
  cases beta with
  | up beta => rfl

/-- In the real physical-boundary branch, the stabilizer of the lift
through the ORIGINAL cuff-axis basepoint is EXACTLY its primitive power
subgroup. Its complete quotient therefore has the ORIGINAL physical period,
not a smaller root's period. Cuff-relative flux remains a separate obligation. -/
theorem actual_boundary_region_stabilizer_physical_period
    (C : Set (Q).model.surface.Point)
    (hC : IsBoundaryFillingCylinder (Q).model (Q).boundary C) :
    ∃ j : Fin (Q).model.boundaries,
      let beta := (Q).boundary.curve j
      let u := Classes.representative K beta.down
      let δ := (deckEquiv K).symm u.deck
      MulAction.stabilizer K (connectedComponentIn
        (OrbitSurface.projection K ⁻¹' (J '' C)) (u.axis 0)) = Subgroup.zpowers δ ∧
      Axial.translationLength (δ : SL(2,ℝ)) = (Q).model.curves.length beta := by
  obtain ⟨j,e,he⟩ := hC
  let beta := (Q).boundary.curve j
  let u := Classes.representative K beta.down
  let U := J '' C
  let eJ := (actual_full_orbit_isometry B hc l s z hz N hN hNon).isEmbedding.homeomorphImage C
  let ee := e.trans eJ
  let : ContractibleSpace (Ici (0:ℝ)) := (convex_Ici (0:ℝ)).contractibleSpace ⟨0,by simp⟩
  let : LocallyPathConnectedSpace (Ici (0:ℝ)) := (convex_Ici (0:ℝ)).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace LoopCircle :=
    inferInstanceAs (LocallyPathConnectedSpace (Quot loopCircleEndpoint))
  let : LocallyPathConnectedSpace U := ee.locallyPathConnectedSpace
  have htrace : (Q).model.curves.trace beta ⊆ C := by
    rw [←he]
    rintro p ⟨t,rfl⟩
    exact (e (t,⟨0,by simp⟩)).property
  have hU (t : ℝ) : OrbitSurface.projection K (u.axis t) ∈ U := by
    have ht : OrbitSurface.projection K (u.axis t) ∈ Classes.trace K beta.down :=
      ⟨u.axis t,mem_range_self t,rfl⟩
    rw [←actual_native_trace_full_orbit B hc l s z hz N hN hNon beta] at ht
    exact image_mono htrace ht
  obtain ⟨g,hg⟩ := connected_stabilizer_eq_zpowers_of_boundary_cylinder K U ee (u.axis 0) (hU 0)
  let H := MulAction.stabilizer K (connectedComponentIn (OrbitSurface.projection K ⁻¹' U) (u.axis 0))
  let : IsCyclic H := (Subgroup.isCyclic_iff_exists_zpowers_eq_top H).mpr ⟨g,hg.symm⟩
  have hmem := primitive_axis_deck_mem_connected_stabilizer K U u hU
  obtain ⟨hH,hperiod⟩ := cyclic_subgroup_containing_axis_eq_zpowers K H u hmem
  refine ⟨j,hH,?_⟩
  rw [actual_native_full_class_period B hc l s z hz N hN hNon]
  exact hperiod

end WP.V5.Stage1.CyclicFaces
