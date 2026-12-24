import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.NativeRegion
import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.NativeAllComponents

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
open WP.Geometry.HyperbolicModel.Axial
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

/-- The SAME actual face is represented with its exact physical area in
a genuine complete cyclic subgroup quotient. Its map to the original
full-K quotient is locally isometric. In the cusp branch the cyclic group
may still be trivial; parabolic type and width are not asserted. -/
theorem actual_cylindrical_face_cyclic_metric_area
    (c : graphFaces B hc l s z hz N hN hNon)
    (hC : IsBoundaryFillingCylinder (Q).model (Q).boundary (graphFaceRegion B hc l s z hz N hN hNon c) ∨
      IsCuspFillingCylinder (Q).model (graphFaceRegion B hc l s z hz N hN hNon c))
    (x : ℍ) (hx : OrbitSurface.projection K x ∈ J '' graphFaceRegion B hc l s z hz N hN hNon c) :
    let U := J '' graphFaceRegion B hc l s z hz N hN hNon c
    let H := componentGroup K U x
    let A := OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H K (componentGroup_le K U x)
    (∃ g : K, H = Subgroup.zpowers (g : SL(2,ℝ))) ∧ MeasurableSet A ∧
      OrbitSurface.area H A = (Q).model.surface.area (graphFaceRegion B hc l s z hz N hN hNon c) ∧
      OrbitSurface.area H A ≠ ⊤ ∧ SubgroupLoops.inclusion H K (componentGroup_le K U x) '' A = U ∧
      ∀ p : OrbitSurface H, ∃ r > 0,
        Isometry (fun q : Metric.ball p r => SubgroupLoops.inclusion H K (componentGroup_le K U x) q.val) := by
  obtain ⟨g,hg⟩ := actual_cylindrical_face_stabilizer_eq_zpowers B hc l s z hz N hN hNon c hC x hx
  obtain ⟨hA,harea,hfin,himage⟩ := actual_cylindrical_face_cover_area B hc l s z hz N hN hNon c hC x hx
  refine ⟨⟨g,?_⟩,hA,harea,hfin,himage,?_⟩
  · change (MulAction.stabilizer K (connectedComponentIn
      (OrbitSurface.projection K ⁻¹' (J '' graphFaceRegion B hc l s z hz N hN hNon c)) x)).map (K).subtype = _
    rw [hg,MonoidHom.map_zpowers]
    rfl
  · exact inclusion_local_isometry _ K _

/-- In the physical-boundary branch this very same complete cyclic
quotient has the ORIGINAL cuff primitive, transported by the actual deck
for the selected lift component, and exactly its positive physical period.
No product-coordinate metric, global face isometry, or area bound is assumed. -/
theorem actual_boundary_face_physical_metric_area
    (c : graphFaces B hc l s z hz N hN hNon)
    (hC : IsBoundaryFillingCylinder (Q).model (Q).boundary (graphFaceRegion B hc l s z hz N hN hNon c))
    (x : ℍ) (hx : OrbitSurface.projection K x ∈ J '' graphFaceRegion B hc l s z hz N hN hNon c) :
    let U := J '' graphFaceRegion B hc l s z hz N hN hNon c
    let H := componentGroup K U x
    let A := OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H K (componentGroup_le K U x)
    ∃ j : Fin (Q).model.boundaries,
      let beta := (Q).boundary.curve j
      let u := Classes.representative K beta.down
      let δ := (deckEquiv K).symm u.deck
      ∃ b : K,
        H = Subgroup.zpowers ((b * δ * b⁻¹ : K) : SL(2,ℝ)) ∧
        translationLength ((b * δ * b⁻¹ : K) : SL(2,ℝ)) = (Q).model.curves.length beta ∧
        2 < |Matrix.trace (((b * δ * b⁻¹ : K) : SL(2,ℝ))).val| ∧
        MeasurableSet A ∧
        OrbitSurface.area H A = (Q).model.surface.area (graphFaceRegion B hc l s z hz N hN hNon c) ∧
        OrbitSurface.area H A ≠ ⊤ ∧ SubgroupLoops.inclusion H K (componentGroup_le K U x) '' A = U ∧
        ∀ p : OrbitSurface H, ∃ r > 0,
          Isometry (fun q : Metric.ball p r => SubgroupLoops.inclusion H K (componentGroup_le K U x) q.val) := by
  obtain ⟨j,b,_hb,_hstab,hgroup,hperiod,hhyper⟩ :=
    actual_boundary_full_cover_all_components B hc l s z hz N hN hNon _ hC x hx
  obtain ⟨hA,harea,hfin,himage⟩ := actual_cylindrical_face_cover_area B hc l s z hz N hN hNon c (Or.inl hC) x hx
  exact ⟨j,b,hgroup,hperiod,hhyper,hA,harea,hfin,himage,inclusion_local_isometry _ K _⟩

end WP.V5.Stage1.CyclicMetric
