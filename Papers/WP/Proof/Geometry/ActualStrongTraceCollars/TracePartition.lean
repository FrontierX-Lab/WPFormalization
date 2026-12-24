import Papers.WP.Proof.Geometry.ActualStrongTraceCollars.CycleCollars

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.StrongTrace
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
local instance traceLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance traceLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "R" => RNRegion.nativeRegion B hc l s z hz N hN hNon D
local notation "J" => nativeGraph B hc l s z hz N hN hNon
local notation "H" => RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon

/-- The SAME exterior component in native coordinates, with the exact
original cycle label from the actual incidence bijection. -/
def outerPiece
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (a : D.rotation.BoundaryCycle N) : Set (Q).model.surface.Point :=
  (H) ⁻¹' ExteriorConsequences.actualCycleComponent B hc l s z hz N hN hNon D hD a

/-- The actual inward collar and corresponding ORIGINAL outer component.
This is a set built from actual maps, not an assumed whole component or
filling/classification predicate. -/
def tracePiece
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) : Set (Q).model.surface.Point :=
  outerPiece B hc l s z hz N hN hNon D hD a ∪
    Set.range (innerCollar B hc l s z hz N hN hNon D hD hC a)

theorem outerPiece_subset_compl_region
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (a : D.rotation.BoundaryCycle N) :
    outerPiece B hc l s z hz N hN hNon D hD a ⊆ (R hD)ᶜ := by
  intro p hp hpr
  have hout := CollarInjectivity.outsideComponent_subset_compl
    (RNRegion.genericRegion B hc l s z hz N hN hNon D hD) _ hp
  exact hout ⟨p,hpr,rfl⟩

theorem outerPiece_ranges_iUnion
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    (⋃ a : D.rotation.BoundaryCycle N,
      outerPiece B hc l s z hz N hN hNon D hD a) = (R hD)ᶜ := by
  rw [show (⋃ a,outerPiece B hc l s z hz N hN hNon D hD a) =
    (H) ⁻¹' (⋃ a,ExteriorConsequences.actualCycleComponent B hc l s z hz N hN hNon D hD a) by
      ext p; simp only [outerPiece,mem_iUnion,mem_preimage]]
  rw [ExteriorConsequences.actualCycleComponent_iUnion,preimage_compl]
  change ((H) ⁻¹' ((H) '' (R hD)))ᶜ = (R hD)ᶜ
  rw [(H).preimage_image]

theorem outerPiece_pairwise_disjoint
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    Pairwise (fun a b : D.rotation.BoundaryCycle N =>
      Disjoint (outerPiece B hc l s z hz N hN hNon D hD a)
        (outerPiece B hc l s z hz N hN hNon D hD b)) := by
  intro a b hab
  exact (ExteriorConsequences.actualCycleComponent_pairwise_disjoint B hc l s z hz N hN hNon D hD hab).preimage _

/-- Inward and outward actual pieces do not overlap: the original zero
circle lies on the inward side, and the exterior component excludes it. -/
theorem outer_inner_disjoint
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a b : D.rotation.BoundaryCycle N) :
    Disjoint (outerPiece B hc l s z hz N hN hNon D hD a)
      (Set.range (innerCollar B hc l s z hz N hN hNon D hD hC b)) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact outerPiece_subset_compl_region B hc l s z hz N hN hNon D hD a hp
    (innerCollar_range_subset B hc l s z hz N hN hNon D hD hC b hq).1

/-- Pairwise disjointness of the ACTUAL assembled trace-complement sets,
with every original label and same actual inward/outward maps retained. -/
theorem tracePiece_pairwise_disjoint
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) :
    Pairwise (fun a b : D.rotation.BoundaryCycle N =>
      Disjoint (tracePiece B hc l s z hz N hN hNon D hD hC a)
        (tracePiece B hc l s z hz N hN hNon D hD hC b)) := by
  intro a b hab
  exact (outerPiece_pairwise_disjoint B hc l s z hz N hN hNon D hD hab).union_right
    (outer_inner_disjoint B hc l s z hz N hN hNon D hD hC a b) |>.union_left
      ((outer_inner_disjoint B hc l s z hz N hN hNon D hD hC b a).symm.union_right
        (innerCollar_ranges_disjoint B hc l s z hz N hN hNon D hD hC hab))

/-- Exact range/coverage in the WHOLE original core minus its SAME actual
graph. No part of the graph is retained and no extra component is omitted. -/
theorem tracePiece_iUnion
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) :
    (⋃ a : D.rotation.BoundaryCycle N,
      tracePiece B hc l s z hz N hN hNon D hD hC a) = Jᶜ := by
  have hG := nativeGraph_subset_region B hc l s z hz N hN hNon D hD
  calc
    _ = (⋃ a,outerPiece B hc l s z hz N hN hNon D hD a) ∪
        (⋃ a,Set.range (innerCollar B hc l s z hz N hN hNon D hD hC a)) := by
      ext p; simp only [tracePiece,mem_iUnion,mem_union,exists_or]
    _ = (R hD)ᶜ ∪ ((R hD) \ J) := by
      rw [outerPiece_ranges_iUnion,innerCollar_ranges_iUnion]
    _ = Jᶜ := by ext p; specialize hG (a:=p); simp only [mem_union,mem_compl_iff,mem_sdiff]; tauto

/-- The zero circle agrees pointwise with the SAME original generic
frontier parametrization and its original cycle-to-Fin enumeration. -/
theorem innerCollar_zero_image
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) (t : LoopCircle) :
    (H) (innerCollar B hc l s z hz N hN hNon D hD hC a (t,⟨0,by simp⟩)) =
      (RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D hD
        (Fintype.equivFin (D.rotation.BoundaryCycle N) a,t)).val := by
  calc
    _ = (H) (RNRegion.cycleBoundaryHomeomorph B hc l s z hz N hN hNon D hD (a,t)).val.val :=
      congrArg (H) (nativeCycleSpineHomeomorph_zero B hc l s z hz N hN hNon D hD hC a t)
    _ = _ := by
      change (H) (RNRegion.cycleBoundaryHomeomorph B hc l s z hz N hN hNon D hD (a,t)).val.val =
        (H) (RNRegion.cycleBoundaryHomeomorph B hc l s z hz N hN hNon D hD
          ((Fintype.equivFin (D.rotation.BoundaryCycle N)).symm
            (Fintype.equivFin (D.rotation.BoundaryCycle N) a),t)).val.val
      rw [Equiv.symm_apply_apply]

/-- Whole actual outer attachment transported only through the already
proved same-core homeomorphism. -/
theorem outerPiece_attachment
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (a : D.rotation.BoundaryCycle N) :
    closure (outerPiece B hc l s z hz N hN hNon D hD a) \
      outerPiece B hc l s z hz N hN hNon D hD a =
      (H) ⁻¹' indexedCircle
        (RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D hD)
        (Fintype.equivFin (D.rotation.BoundaryCycle N) a) := by
  unfold outerPiece
  rw [← (H).preimage_closure,← preimage_sdiff,ExteriorConsequences.actualCycleComponent_attachment]

/-- The actual two sides meet at EXACTLY the same WHOLE original zero
circle; this is not a weaker nonempty-incidence or arbitrary circle choice. -/
theorem innerCollar_zero_range_eq_attachment
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) :
    Set.range (fun t : LoopCircle => innerCollar B hc l s z hz N hN hNon D hD hC a (t,⟨0,by simp⟩)) =
      closure (outerPiece B hc l s z hz N hN hNon D hD a) \
        outerPiece B hc l s z hz N hN hNon D hD a := by
  rw [outerPiece_attachment]
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,(innerCollar_zero_image B hc l s z hz N hN hNon D hD hC a t).symm⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,(H).injective ((innerCollar_zero_image B hc l s z hz N hN hNon D hD hC a t).trans ht)⟩

/-- The whole CLOSED outer model lies in its assembled actual trace set,
including every attachment point via the proved original zero circle. -/
theorem closure_outerPiece_subset_tracePiece
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) :
    closure (outerPiece B hc l s z hz N hN hNon D hD a) ⊆
      tracePiece B hc l s z hz N hN hNon D hD hC a := by
  intro p hp
  by_cases hv : p ∈ outerPiece B hc l s z hz N hN hNon D hD a
  · exact Or.inl hv
  · have hZero : p ∈ Set.range (fun t : LoopCircle =>
        innerCollar B hc l s z hz N hN hNon D hD hC a (t,⟨0,by simp⟩)) :=
      (innerCollar_zero_range_eq_attachment B hc l s z hz N hN hNon D hD hC a).symm ▸ ⟨hp,hv⟩
    obtain ⟨t,ht⟩ := hZero
    exact Or.inr ⟨(t,⟨0,by simp⟩),ht⟩

end WP.V5.Stage1.StrongTrace
