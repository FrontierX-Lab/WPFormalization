import Papers.WP.Proof.Geometry.ActualTraceFillingModels.Alignment
import Papers.WP.Proof.Geometry.ActualTraceFillingModels.ClosedGluing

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
local instance diskLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance diskLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "R" => RNRegion.nativeRegion B hc l s z hz N hN hNon D
local notation "J" => nativeGraph B hc l s z hz N hN hNon
local notation "H" => RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon

local notation "V" => ExteriorConsequences.actualCycleComponent B hc l s z hz N hN hNon D
local notation "E" => RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D
/-- The complete closed disk plus actual infinite inward collar is the
WHOLE actual trace piece, homeomorphic to the full plane including centre. -/
theorem disk_tracePiece_homeomorph
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N)
    (h : RelativeDisk (V hD a)
      (indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a))) :
    Nonempty (ℂ ≃ₜ tracePiece B hc l s z hz N hN hNon D hD hC a) := by
  obtain ⟨e,hpos,hboundary⟩ := h
  have hzero : Set.range (fun t => (e (diskBoundary t)).val) =
      indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a) := by
    rw [show Set.range (fun t => (e (diskBoundary t)).val) =
      (fun x => (e x).val) '' Set.range diskBoundary from Set.range_comp (fun x : ClosedDisk => (e x).val) (fun t : LoopCircle => diskBoundary t),diskBoundary_range]
    exact hboundary
  obtain ⟨r,halign⟩ := actual_zero_alignment B hc l s z hz N hN hNon D hD hC a e
    diskBoundary diskBoundary_injective hzero
  let Rp := r.prodCongr (Homeomorph.refl Ray)
  let g : ClosedDisk → ℂ := Subtype.val
  let k : LoopCircle × Ray → ℂ := radialValue ∘ Rp
  have hg : _root_.Topology.IsClosedEmbedding g := Metric.isClosed_closedBall.isClosedEmbedding_subtypeVal
  have hk : _root_.Topology.IsClosedEmbedding k := radialValue_isClosedEmbedding.comp Rp.isClosedEmbedding
  have hkRange : Set.range k = {z : ℂ | 1 ≤ ‖z‖} := by
    rw [show Set.range k = radialValue '' Set.range Rp from Set.range_comp _ _,
      Set.range_eq_univ.mpr Rp.surjective,image_univ,radialValue_range]
  have hcover : Set.range g ∪ Set.range k = univ := by
    ext z0
    constructor
    · intro _
      exact mem_univ _
    · intro _
      by_cases hz0 : ‖z0‖ ≤ 1
      · exact Or.inl ⟨⟨z0,by change dist z0 0 ≤ 1;simpa only [dist_zero_right] using hz0⟩,rfl⟩
      · right
        rw [hkRange]
        exact le_of_lt (lt_of_not_ge hz0)
  have hDomain : ∀ x y,g x=k y ↔ x=diskBoundary (r y.1) ∧ y.2.val=0 := by
    intro x y
    constructor
    · intro hxy
      have hx : ‖x.val‖ ≤ 1 := by
        have hx0 : dist x.val 0 ≤ 1 := x.property
        simpa only [dist_zero_right] using hx0
      have hn := congrArg norm hxy
      change ‖x.val‖=‖radialValue (Rp y)‖ at hn
      rw [radialValue_norm] at hn
      change ‖x.val‖=1+y.2.val at hn
      have hy0 : y.2.val=0 := by have hy : 0 ≤ y.2.val := y.2.property;linarith
      have hyr : y.2=(⟨0,by simp⟩ : Ray) := Subtype.ext hy0
      have hv : x.val=unitValue (r y.1) := by
        change x.val=radialValue (r y.1,y.2) at hxy
        rwa [hyr,radialValue_zero] at hxy
      exact ⟨Subtype.ext hv,hy0⟩
    · rintro ⟨hx,hy⟩
      rw [hx]
      change unitValue (r y.1)=radialValue (r y.1,y.2)
      rw [show y.2=(⟨0,by simp⟩ : Ray) from Subtype.ext hy,radialValue_zero]
  let p := outerModelInComplement B hc l s z hz N hN hNon D hD hC a e
  let m := innerInComplement B hc l s z hz N hN hNon D hD hC a
  have hp := outerModelInComplement_isClosedEmbedding B hc l s z hz N hN hNon D hD hC a e
  have hm := innerInComplement_isClosedEmbedding B hc l s z hz N hN hNon D hD hC a
  have hb : ∀ x : ClosedDisk,x ∉ {z : ClosedDisk | dist z.val 0 < 1} → ∃ t,diskBoundary t=x := by
    intro x hx
    have hle : dist x.val 0 ≤ 1 := x.property
    have heq : dist x.val 0=1 := le_antisymm hle (not_lt.mp hx)
    have hxmem : x ∈ Set.range diskBoundary := by
      rw [diskBoundary_range]
      exact heq
    exact hxmem
  have hcompat : ∀ x y,g x=k y ↔ p x=m y := by
    intro x y
    exact (hDomain x y).trans (actual_cross_boundary B hc l s z hz N hN hNon D hD hC a e
      diskBoundary {z : ClosedDisk | dist z.val 0 < 1} hpos hb r halign x y).symm
  obtain ⟨Fplane,_hg,_hk⟩ := closed_cover_gluing g k hg hk hcover p m hp hm hcompat
  have hUnion : Set.range p ∪ Set.range m =
      (Subtype.val : {q : (Q).model.surface.Point | q ∉ J} → (Q).model.surface.Point) ⁻¹'
        tracePiece B hc l s z hz N hN hNon D hD hC a := by
    rw [outerModelInComplement_range,innerInComplement_range,← preimage_union,← tracePiece_eq_closed_outer_union]
  exact ⟨Fplane.trans ((Homeomorph.setCongr hUnion).trans (complementSubsetHomeomorph J
    (tracePiece B hc l s z hz N hN hNon D hD hC a)
    (tracePiece_subset_complement B hc l s z hz N hN hNon D hD hC a)))⟩

/-- EXACT plane alternative on the original WHOLE actual component. -/
theorem relativeDisk_whole_component_plane
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N)
    (h : RelativeDisk (V hD a)
      (indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a)))
    {p : (Q).model.surface.Point} (hp : p ∈ tracePiece B hc l s z hz N hN hNon D hD hC a) :
    Nonempty ((connectedComponentIn Jᶜ p) ≃ₜ ℂ) := by
  obtain ⟨e⟩ := disk_tracePiece_homeomorph B hc l s z hz N hN hNon D hD hC a h
  exact ⟨(e.trans (Homeomorph.setCongr
    (connectedComponentIn_eq_tracePiece B hc l s z hz N hN hNon D hD hC a hp).symm)).symm⟩

end WP.V5.Stage1.TraceModels
