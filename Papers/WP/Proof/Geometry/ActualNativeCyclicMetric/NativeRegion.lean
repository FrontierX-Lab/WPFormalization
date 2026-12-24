import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ComponentArea
import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.NativeCylinder
import Papers.WP.Proof.Geometry.ActualNativeFaceMetric.GraphBoundary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical Pointwise
namespace WP.V5.Stage1.CyclicMetric
open Set _root_.Topology MeasureTheory
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open StrongTrace NativeFaces NativeFaceMetric CyclicFaces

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

/-- The literal actual native face is Borel even when it includes physical
boundary. No globally open plane realization is assumed. -/
theorem actual_native_face_region_measurable
    (c : graphFaces B hc l s z hz N hN hNon) :
    MeasurableSet (graphFaceRegion B hc l s z hz N hN hNon c) := by
  let O : Set (Q).model.surface.Point := (nativeGraph B hc l s z hz N hN hNon)ᶜ
  have hO : IsOpen O := (nativeGraph_compact B hc l s z hz N hN hNon).isClosed.isOpen_compl
  have hclosed : IsClosed ((ConnectedComponents.mk : O → ConnectedComponents O) ⁻¹' {c}) := by
    obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe c
    have he : ((ConnectedComponents.mk : O → ConnectedComponents O) ⁻¹' {ConnectedComponents.mk p}) =
        connectedComponent p := by
      ext q
      exact ConnectedComponents.coe_eq_coe'
    rw [he]
    exact isClosed_connectedComponent
  exact MeasurableSet.subtype_image hO.measurableSet hclosed.measurableSet

/-- True path connectedness of the SAME full-orbit image, using only the
source-exact cylindrical classification, not a monodromy assumption. -/
theorem actual_cylindrical_region_pathConnected (C : Set (Q).model.surface.Point)
    (hC : IsBoundaryFillingCylinder (Q).model (Q).boundary C ∨ IsCuspFillingCylinder (Q).model C) :
    PathConnectedSpace (J '' C) := by
  let : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let : PathConnectedSpace LoopCircle :=
    (show Function.Surjective (Quot.mk loopCircleEndpoint) from Quot.exists_rep).pathConnectedSpace
      continuous_quot_mk
  let eJ := (actual_full_orbit_isometry B hc l s z hz N hN hNon).isEmbedding.homeomorphImage C
  rcases hC with ⟨_j,e,_he⟩ | ⟨⟨e⟩,_hproper⟩
  · let : ContractibleSpace (Ici (0:ℝ)) := (convex_Ici (0:ℝ)).contractibleSpace ⟨0,by simp⟩
    exact (e.trans eJ).pathConnectedSpace
  · exact (e.trans eJ).pathConnectedSpace

/-- A genuine Borel finite-area subset of the COMPLETE actual stabilizer
quotient represents precisely the SAME native cylindrical face. The area
and original projection image are proved, not supplied as model fields. -/
theorem actual_cylindrical_face_cover_area
    (c : graphFaces B hc l s z hz N hN hNon)
    (hC : IsBoundaryFillingCylinder (Q).model (Q).boundary (graphFaceRegion B hc l s z hz N hN hNon c) ∨
      IsCuspFillingCylinder (Q).model (graphFaceRegion B hc l s z hz N hN hNon c))
    (x : ℍ) (hx : OrbitSurface.projection K x ∈ J '' graphFaceRegion B hc l s z hz N hN hNon c) :
    let U := J '' graphFaceRegion B hc l s z hz N hN hNon c
    let H := componentGroup K U x
    let A := OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H K (componentGroup_le K U x)
    MeasurableSet A ∧
      OrbitSurface.area H A = (Q).model.surface.area (graphFaceRegion B hc l s z hz N hN hNon c) ∧
      OrbitSurface.area H A ≠ ⊤ ∧
      SubgroupLoops.inclusion H K (componentGroup_le K U x) '' A = U := by
  let C := graphFaceRegion B hc l s z hz N hN hNon c
  let U := J '' C
  let H := componentGroup K U x
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H K (componentGroup_le K U x)
  let : PathConnectedSpace U := actual_cylindrical_region_pathConnected B hc l s z hz N hN hNon C hC
  have hU : MeasurableSet U :=
    (actual_native_full_orbit_closedEmbedding B hc l s z hz N hN hNon).measurableEmbedding.measurableSet_image.mpr
      (actual_native_face_region_measurable B hc l s z hz N hN hNon c)
  have hArea := (component_area_eq_region K U hU x hx).trans
    (actual_native_area_eq_orbit_image B hc l s z hz N hN hNon C).symm
  refine ⟨component_quotient_image_measurableSet K U hU x hx,hArea,?_,
    inclusion_image_component_eq_region K U x hx⟩
  rw [hArea]
  exact ne_top_of_le_ne_top (Q).model.surface.finite_area (measure_mono (subset_univ _))

end WP.V5.Stage1.CyclicMetric
