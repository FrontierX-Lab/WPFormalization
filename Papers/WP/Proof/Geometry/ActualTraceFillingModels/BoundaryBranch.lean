import Papers.WP.Proof.Geometry.ActualTraceFillingModels.DiskBranch

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.TraceModels
open StrongTrace TraceComponents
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
local instance boundaryLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance boundaryLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "R" => RNRegion.nativeRegion B hc l s z hz N hN hNon D
local notation "J" => nativeGraph B hc l s z hz N hN hNon
local notation "H" => RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon

local notation "V" => ExteriorConsequences.actualCycleComponent B hc l s z hz N hN hNon D
local notation "E" => RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D
/-- Whole actual boundary cylinder, retaining EXACTLY the original
physical slot j and its original primitive boundary curve. The closed
annulus endpoint is included; no abstract open annulus replaces it. -/
theorem boundary_tracePiece_homeomorph
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) (j : Fin (Q).model.boundaries)
    (h : RelativeBoundaryAnnulus (V hD a)
      (indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a))
      (indexedCircle (PhysicalBoundary.actualPhysicalCircleSystem B hc l s z hz N hN hNon) j)) :
    ∃ Fnative : (LoopCircle × Ray) ≃ₜ tracePiece B hc l s z hz N hN hNon D hD hC a,
      Set.range (fun t : LoopCircle => (Fnative (t,⟨0,by simp⟩)).val) =
        (Q).model.curves.trace ((Q).boundary.curve j) := by
  obtain ⟨e,hpos,hzero,hphysical⟩ := h
  let b : C(LoopCircle,LoopCircle × unitInterval) := ⟨fun t => (t,0),by fun_prop⟩
  have hb : Function.Injective b := by intro x y he;exact congrArg Prod.fst he
  obtain ⟨r,halign⟩ := actual_zero_alignment B hc l s z hz N hN hNon D hD hC a e b hb hzero
  let p := outerModelInComplement B hc l s z hz N hN hNon D hD hC a e
  let m := innerInComplement B hc l s z hz N hN hNon D hD hC a
  have hp := outerModelInComplement_isClosedEmbedding B hc l s z hz N hN hNon D hD hC a e
  have hm := innerInComplement_isClosedEmbedding B hc l s z hz N hN hNon D hD hC a
  have hboundary : ∀ x : LoopCircle × unitInterval,x ∉ {z : LoopCircle × unitInterval | 0<z.2.val} →
      ∃ t,b t=x := by
    intro x hx
    have hx0 : 0 ≤ x.2.val := x.2.property.1
    have he : x.2.val=0 := le_antisymm (not_lt.mp hx) hx0
    exact ⟨x.1,Prod.ext rfl (Subtype.ext he.symm)⟩
  have hcompat : ∀ x y,boundaryOuter r x=boundaryInner y ↔ p x=m y := by
    intro x y
    have ht := actual_cross_boundary B hc l s z hz N hN hNon D hD hC a e b
      {z : LoopCircle × unitInterval | 0<z.2.val} hpos hboundary r halign x y
    constructor
    · intro he
      obtain ⟨hc0,hu0,hv0⟩ := (boundary_cross r x y).mp he
      exact ht.mpr ⟨Prod.ext hc0 (Subtype.ext hu0),hv0⟩
    · intro he
      obtain ⟨hx,hy⟩ := ht.mp he
      have hc0 := congrArg Prod.fst hx
      have hu0 := congrArg (fun q : LoopCircle × unitInterval => q.2.val) hx
      exact (boundary_cross r x y).mpr ⟨hc0,hu0,hy⟩
  obtain ⟨Fwhole,hOuter,_hInner⟩ := closed_cover_gluing (boundaryOuter r) boundaryInner
    (boundaryOuter_isClosedEmbedding r) boundaryInner_isClosedEmbedding (boundary_cover r) p m hp hm hcompat
  have hUnion : Set.range p ∪ Set.range m =
      (Subtype.val : {q : (Q).model.surface.Point | q ∉ J} → (Q).model.surface.Point) ⁻¹'
        tracePiece B hc l s z hz N hN hNon D hD hC a := by
    rw [outerModelInComplement_range,innerInComplement_range,← preimage_union,← tracePiece_eq_closed_outer_union]
  let Fnative : (LoopCircle × Ray) ≃ₜ tracePiece B hc l s z hz N hN hNon D hD hC a :=
    Fwhole.trans ((Homeomorph.setCongr hUnion).trans (complementSubsetHomeomorph J
      (tracePiece B hc l s z hz N hN hNon D hD hC a)
      (tracePiece_subset_complement B hc l s z hz N hN hNon D hD hC a)))
  have hparam : ∀ t : LoopCircle,(Fnative (t,⟨0,by simp⟩)).val = (p (r t,1)).val := by
    intro t
    have he := hOuter (r t,1)
    rw [boundary_physical_zero] at he
    have hv := congrArg (fun q : {x : (Q).model.surface.Point | x ∉ J} => q.val) he
    exact hv
  have hRange : Set.range (fun t : LoopCircle => (Fnative (t,⟨0,by simp⟩)).val) =
      (H) ⁻¹' indexedCircle (PhysicalBoundary.actualPhysicalCircleSystem B hc l s z hz N hN hNon) j := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      change (H) (Fnative (t,⟨0,by simp⟩)).val ∈ indexedCircle
        (PhysicalBoundary.actualPhysicalCircleSystem B hc l s z hz N hN hNon) j
      rw [← hphysical]
      refine ⟨r t,?_⟩
      exact ((congrArg (H) (hparam t)).trans
        (outerModelInComplement_image B hc l s z hz N hN hNon D hD hC a e (r t,1))).symm
    · intro hx
      change (H) x ∈ indexedCircle
        (PhysicalBoundary.actualPhysicalCircleSystem B hc l s z hz N hN hNon) j at hx
      rw [← hphysical] at hx
      obtain ⟨c,hc0⟩ := hx
      refine ⟨r.symm c,?_⟩
      apply (H).injective
      calc
        _ = (e (r (r.symm c),1)).val := (congrArg (H) (hparam (r.symm c))).trans
          (outerModelInComplement_image B hc l s z hz N hN hNon D hD hC a e _)
        _ = (e (c,1)).val := by rw [r.apply_symm_apply]
        _ = (H) x := hc0
  exact ⟨Fnative,hRange.trans (physicalCircle_preimage B hc l s z hz N hN hNon j)⟩

/-- EXACT original boundary-filling-cylinder alternative on the WHOLE
actual component, with its original physical R.curve j. -/
theorem relativeBoundary_whole_component_isBoundaryFillingCylinder
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) (j : Fin (Q).model.boundaries)
    (h : RelativeBoundaryAnnulus (V hD a)
      (indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a))
      (indexedCircle (PhysicalBoundary.actualPhysicalCircleSystem B hc l s z hz N hN hNon) j))
    {p : (Q).model.surface.Point} (hp : p ∈ tracePiece B hc l s z hz N hN hNon D hD hC a) :
    WP.External.ShortFullFillingGeometry.IsBoundaryFillingCylinder (Q).model (Q).boundary
      (connectedComponentIn Jᶜ p) := by
  obtain ⟨Fnative,hRange⟩ := boundary_tracePiece_homeomorph B hc l s z hz N hN hNon D hD hC a j h
  refine ⟨j,Fnative.trans (Homeomorph.setCongr
    (connectedComponentIn_eq_tracePiece B hc l s z hz N hN hNon D hD hC a hp).symm),?_⟩
  exact hRange

end WP.V5.Stage1.TraceModels
