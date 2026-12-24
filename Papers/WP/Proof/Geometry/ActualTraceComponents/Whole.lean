import Papers.WP.Proof.Geometry.ActualTraceComponents.Connected
import Papers.WP.Proof.Geometry.ActualSupportFilling.ComponentAssembly

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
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
local instance wholeLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance wholeLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "R" => RNRegion.nativeRegion B hc l s z hz N hN hNon D
local notation "J" => nativeGraph B hc l s z hz N hN hNon
local notation "H" => RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon

/-- Every ACTUAL assembled fibre is its WHOLE original connected component
in Q minus the SAME actual graph. All finite-partition hypotheses are proved
from the actual RN, full collar and original exterior components. -/
theorem connectedComponentIn_eq_tracePiece
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N)
    {p : (Q).model.surface.Point} (hp : p ∈ tracePiece B hc l s z hz N hN hNon D hD hC a) :
    connectedComponentIn Jᶜ p = tracePiece B hc l s z hz N hN hNon D hD hC a := by
  have hpJ := tracePiece_subset_complement B hc l s z hz N hN hNon D hD hC a hp
  let A : D.rotation.BoundaryCycle N → Set {p : (Q).model.surface.Point | p ∉ J} :=
    fun i => Subtype.val ⁻¹' tracePiece B hc l s z hz N hN hNon D hD hC i
  have hcover : ⋃ i,A i = univ := by
    ext q
    constructor
    · intro _
      exact mem_univ _
    · intro _
      have hq : q.val ∈ ⋃ i,tracePiece B hc l s z hz N hN hNon D hD hC i :=
        (tracePiece_iUnion B hc l s z hz N hN hNon D hD hC).symm ▸ q.property
      obtain ⟨i,hi⟩ := mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨i,hi⟩
  have he := SupportFilling.component_eq_of_finite_closed_partition A
    (tracePiece_closed_in_complement B hc l s z hz N hN hNon D hD hC)
    (tracePiece_preconnected_in_complement B hc l s z hz N hN hNon D hD hC)
    (fun i j hij => (tracePiece_pairwise_disjoint B hc l s z hz N hN hNon D hD hC hij).preimage _)
    hcover a (x:=⟨p,hpJ⟩) hp
  rw [connectedComponentIn_eq_image hpJ,he]
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hq
    exact ⟨⟨q,tracePiece_subset_complement B hc l s z hz N hN hNon D hD hC a hq⟩,hq,rfl⟩

/-- Every point off the SAME actual graph has a UNIQUE original cycle
label for its whole component. No incidence/component map is assumed. -/
theorem traceComponent_unique_cycle
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (p : (Q).model.surface.Point) (hp : p ∉ J) :
    ∃! a : D.rotation.BoundaryCycle N,
      connectedComponentIn Jᶜ p = tracePiece B hc l s z hz N hN hNon D hD hC a := by
  have hq : p ∈ ⋃ i,tracePiece B hc l s z hz N hN hNon D hD hC i :=
    (tracePiece_iUnion B hc l s z hz N hN hNon D hD hC).symm ▸ hp
  obtain ⟨a,ha⟩ := mem_iUnion.mp hq
  refine ⟨a,connectedComponentIn_eq_tracePiece B hc l s z hz N hN hNon D hD hC a ha,?_⟩
  intro b hb
  by_contra hba
  have hpb : p ∈ tracePiece B hc l s z hz N hN hNon D hD hC b :=
    hb ▸ mem_connectedComponentIn hp
  exact Set.disjoint_left.mp (tracePiece_pairwise_disjoint B hc l s z hz N hN hNon D hD hC hba) hpb ha

/-- The genuine actual closed cusp end remains inside the WHOLE component,
with the same original outside model and original cycle label. -/
theorem properCusp_range_in_whole_component
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N)
    (f : ClosedLoop (Space K C)) (CE : CuspEndBoundedBy f)
    (hRange : Set.range CE.map = closure
      (ExteriorConsequences.actualCycleComponent B hc l s z hz N hN hNon D hD a))
    {p : (Q).model.surface.Point} (hp : p ∈ tracePiece B hc l s z hz N hN hNon D hD hC a) :
    (H) ⁻¹' Set.range CE.map ⊆ connectedComponentIn Jᶜ p := by
  rw [connectedComponentIn_eq_tracePiece B hc l s z hz N hN hNon D hD hC a hp]
  exact properCusp_range_in_tracePiece B hc l s z hz N hN hNon D hD hC a f CE hRange

/-- ONE genuine strong RN supplies the whole-component theorem on this
actual graph-monodromy support. No collar, connected-fibre, closedness or
component-classification premise is added to this existence conclusion. -/
theorem actual_support_whole_trace_components_exists
    (ha : ∀ a : N.Edge, ∃ axis : ℝ → ℍ, Isometry axis ∧
      ∀ t, N.curve a t = B.surface.project (axis t)) :
    ∃ D : NeighborhoodData N,
      ∃ hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model,
      ∃ hC : SpineCollars D,
      ∀ p : (Q).model.surface.Point, p ∉ J →
        ∃! a : D.rotation.BoundaryCycle N,
          connectedComponentIn Jᶜ p = tracePiece B hc l s z hz N hN hNon D hD hC a := by
  obtain ⟨D,hD,hC⟩ := actual_support_collared_neighborhood B hc l s z hz N hN hNon ha
  exact ⟨D,hD,hC,traceComponent_unique_cycle B hc l s z hz N hN hNon D hD hC⟩

end WP.V5.Stage1.TraceComponents
