import Papers.WP.Proof.Geometry.ActualTraceComponents.Whole
import Papers.WP.Proof.External.ShortFullFillingGeometry

/-! OWN full-model and proper-end transport on the same actual core. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w
namespace WP.V5.Stage1.TraceComponents
open Set WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Critical.PantsCluster

/-- Flatten only an actual subset already proved to avoid the same graph. -/
def complementSubsetHomeomorph {X : Type u} [TopologicalSpace X]
    (J A : Set X) (hA : A ⊆ Jᶜ) :
    ((Subtype.val : {p : X | p ∉ J} → X) ⁻¹' A) ≃ₜ A where
  toFun p := ⟨p.val.val,p.property⟩
  invFun p := ⟨⟨p.val,hA p.property⟩,p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A genuine proper closed cusp end transports through a GIVEN actual
homeomorphism, including the entire zero circle and exact frontier. -/
def transportCuspEnd {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ₜ Y) (f : ClosedLoop X) (CE : CuspEndBoundedBy f) :
    CuspEndBoundedBy (mapClosedLoop ⟨e,e.continuous⟩ f) where
  map := (⟨e,e.continuous⟩ : C(X,Y)).comp CE.map
  closedEmbedding := e.isClosedEmbedding.comp CE.closedEmbedding
  boundary z := by
    change e (CE.map (z,⟨0,by simp⟩)) = (mapClosedLoop ⟨e,e.continuous⟩ f).circleMap z
    rw [mapClosedLoop_circleMap,CE.boundary]
    rfl
  inner_open := by
    change IsOpen ((fun z => e (CE.map z)) '' {p : LoopCircle × Ici (0 : ℝ) | 0 < p.2.val})
    rw [← image_image]
    exact e.isOpenMap _ CE.inner_open
  frontier_eq := by
    change frontier (Set.range (e ∘ CE.map)) = (mapClosedLoop ⟨e,e.continuous⟩ f).trace
    rw [range_comp,← e.image_frontier,CE.frontier_eq,mapClosedLoop_trace]
    rfl

theorem transportCuspEnd_range {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ₜ Y) (f : ClosedLoop X) (CE : CuspEndBoundedBy f) :
    Set.range (transportCuspEnd e f CE).map = e '' Set.range CE.map :=
  Set.range_comp e CE.map

end WP.V5.Stage1.TraceComponents

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.TraceComponents
open StrongTrace
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.V5.Stage1.SupportRelativeCandidate WP.External.ShortComplementaryRegionGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ δ ∈ s, ¬SimpleTrace B δ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "C" => FiniteCut.pieceDomain l.group F z
local instance modelLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance modelLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "J" => nativeGraph B hc l s z hz N hN hNon
local notation "H" => RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon
local notation "V" => ExteriorConsequences.actualCycleComponent B hc l s z hz N hN hNon D

/-- The WHOLE original outer closure through the SAME core homeomorphism. -/
def outerClosureHomeomorph
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (a : D.rotation.BoundaryCycle N) :
    closure (V hD a) ≃ₜ closure (outerPiece B hc l s z hz N hN hNon D hD a) :=
  ((H).symm.image (closure (V hD a))).trans (Homeomorph.setCongr (by
    rw [(H).image_symm,(H).preimage_closure]
    rfl))

/-- The actual full outer model as a closed embedded map into the SAME
graph complement. This construction applies uniformly to the exact closed
disk, bounded annulus and cusp models; no model is assumed of the union. -/
def outerModelInComplement {M : Type w} [TopologicalSpace M]
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) (e : M ≃ₜ closure (V hD a)) :
    C(M,{p : (Q).model.surface.Point | p ∉ J}) where
  toFun p := ⟨(outerClosureHomeomorph B hc l s z hz N hN hNon D hD a (e p)).val,
    tracePiece_subset_complement B hc l s z hz N hN hNon D hD hC a
      (closure_outerPiece_subset_tracePiece B hc l s z hz N hN hNon D hD hC a
        (outerClosureHomeomorph B hc l s z hz N hN hNon D hD a (e p)).property)⟩
  continuous_toFun := (continuous_subtype_val.comp
    ((outerClosureHomeomorph B hc l s z hz N hN hNon D hD a).continuous.comp e.continuous)).subtype_mk _

theorem outerModelInComplement_image {M : Type w} [TopologicalSpace M]
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N)
    (e : M ≃ₜ closure (V hD a)) (p : M) :
    (H) (outerModelInComplement B hc l s z hz N hN hNon D hD hC a e p).val = (e p).val :=
  (H).apply_symm_apply _

theorem outerModelInComplement_isClosedEmbedding {M : Type w} [TopologicalSpace M]
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) (e : M ≃ₜ closure (V hD a)) :
    _root_.Topology.IsClosedEmbedding (outerModelInComplement B hc l s z hz N hN hNon D hD hC a e) := by
  apply _root_.Topology.IsClosedEmbedding.of_comp _root_.Topology.IsEmbedding.subtypeVal
  exact isClosed_closure.isClosedEmbedding_subtypeVal.comp
    ((outerClosureHomeomorph B hc l s z hz N hN hNon D hD a).isClosedEmbedding.comp e.isClosedEmbedding)

theorem outerModelInComplement_range {M : Type w} [TopologicalSpace M]
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) (e : M ≃ₜ closure (V hD a)) :
    Set.range (outerModelInComplement B hc l s z hz N hN hNon D hD hC a e) =
      (Subtype.val : {p : (Q).model.surface.Point | p ∉ J} → (Q).model.surface.Point) ⁻¹'
        closure (outerPiece B hc l s z hz N hN hNon D hD a) := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact (outerClosureHomeomorph B hc l s z hz N hN hNon D hD a (e q)).property
  · intro hp
    let E := e.trans (outerClosureHomeomorph B hc l s z hz N hN hNon D hD a)
    refine ⟨E.symm ⟨p.val,hp⟩,?_⟩
    apply Subtype.ext
    exact congrArg (fun q : closure (outerPiece B hc l s z hz N hN hNon D hD a) => q.val)
      (E.apply_symm_apply ⟨p.val,hp⟩)

end WP.V5.Stage1.TraceComponents
