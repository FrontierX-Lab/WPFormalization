import Papers.WP.Proof.Geometry.ActualTraceFillingModels.BoundaryDomain
import Papers.WP.Proof.Geometry.ActualTraceComponents.CuspAlternative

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
local instance alignmentLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance alignmentLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "R" => RNRegion.nativeRegion B hc l s z hz N hN hNon D
local notation "J" => nativeGraph B hc l s z hz N hN hNon
local notation "H" => RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon

local notation "V" => ExteriorConsequences.actualCycleComponent B hc l s z hz N hN hNon D
local notation "E" => RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D
/-- Exact original zero-circle alignment for ANY complete outside model.
The actual range equality and injective circle map are supplied by its old
relative model, not by an assumed homeomorphism of the glued trace piece. -/
theorem actual_zero_alignment {M : Type w} [TopologicalSpace M]
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N)
    (e : M ≃ₜ closure (V hD a)) (b : C(LoopCircle,M)) (hb : Function.Injective b)
    (hzero : Set.range (fun t : LoopCircle => (e (b t)).val) =
      indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a)) :
    ∃ r : LoopCircle ≃ₜ LoopCircle, ∀ t,
      outerModelInComplement B hc l s z hz N hN hNon D hD hC a e (b (r t)) =
        innerInComplement B hc l s z hz N hN hNon D hD hC a (t,⟨0,by simp⟩) := by
  let f : C(LoopCircle,Space K C) := ⟨fun t =>
    (H) (innerCollar B hc l s z hz N hN hNon D hD hC a (t,⟨0,by simp⟩)),
    (H).continuous.comp ((innerCollar B hc l s z hz N hN hNon D hD hC a).continuous.comp (by fun_prop))⟩
  let g : C(LoopCircle,Space K C) := ⟨fun t => (e (b t)).val,
    continuous_subtype_val.comp (e.continuous.comp b.continuous)⟩
  have hf : Function.Injective f := by
    intro t u h
    have h0 := (H).injective h
    have h1 := (innerInComplement_isClosedEmbedding B hc l s z hz N hN hNon D hD hC a).injective
      (Subtype.ext h0)
    exact congrArg Prod.fst h1
  have hg : Function.Injective g := by
    intro t u h
    exact hb (e.injective (Subtype.ext h))
  have hrange : Set.range f = Set.range g := by
    rw [show Set.range g = indexedCircle (E hD)
      (Fintype.equivFin (D.rotation.BoundaryCycle N) a) from hzero]
    have heq : (fun t : LoopCircle => f t) = fun t =>
        (E hD (Fintype.equivFin (D.rotation.BoundaryCycle N) a,t)).val := by
      funext t
      exact innerCollar_zero_image B hc l s z hz N hN hNon D hD hC a t
    change Set.range (fun t => f t) = _
    rw [heq]
    rfl
  obtain ⟨r,hr⟩ := CollarInjectivity.same_range_circle_reparam f g hf hg hrange
  refine ⟨r,?_⟩
  intro t
  apply Subtype.ext
  apply (H).injective
  exact (outerModelInComplement_image B hc l s z hz N hN hNon D hD hC a e _).trans (hr t)

/-- Full actual cross-fibre identification from the actual positive outer
range and its whole boundary. These are old relative-model clauses; the
cross-fibre conclusion itself is proved, never a source field. -/
theorem actual_cross_boundary {M : Type w} [TopologicalSpace M]
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N)
    (e : M ≃ₜ closure (V hD a)) (b : C(LoopCircle,M)) (P : Set M)
    (hpos : (fun x => (e x).val) '' P = V hD a)
    (hb : ∀ x,x ∉ P → ∃ t,b t=x)
    (r : LoopCircle ≃ₜ LoopCircle)
    (halign : ∀ t,outerModelInComplement B hc l s z hz N hN hNon D hD hC a e (b (r t)) =
      innerInComplement B hc l s z hz N hN hNon D hD hC a (t,⟨0,by simp⟩))
    (x : M) (y : LoopCircle × Ray) :
    outerModelInComplement B hc l s z hz N hN hNon D hD hC a e x =
      innerInComplement B hc l s z hz N hN hNon D hD hC a y ↔
        x=b (r y.1) ∧ y.2.val=0 := by
  constructor
  · intro hxy
    have hnot : x ∉ P := by
      intro hx
      have hV : (e x).val ∈ V hD a := hpos.subset ⟨x,hx,rfl⟩
      have ho : (outerModelInComplement B hc l s z hz N hN hNon D hD hC a e x).val ∈
          outerPiece B hc l s z hz N hN hNon D hD a := by
        change (H) (outerModelInComplement B hc l s z hz N hN hNon D hD hC a e x).val ∈ V hD a
        rw [outerModelInComplement_image]
        exact hV
      have hi := (innerCollar_range_subset B hc l s z hz N hN hNon D hD hC a ⟨y,rfl⟩).1
      exact outerPiece_subset_compl_region B hc l s z hz N hN hNon D hD a ho
        ((congrArg Subtype.val hxy).symm ▸ hi)
    obtain ⟨t,ht⟩ := hb x hnot
    let u := r.symm t
    have hbx : b (r u)=x := by rw [show r u=t from r.apply_symm_apply t];exact ht
    have he : innerInComplement B hc l s z hz N hN hNon D hD hC a (u,⟨0,by simp⟩) =
        innerInComplement B hc l s z hz N hN hNon D hD hC a y :=
      (halign u).symm.trans ((congrArg (outerModelInComplement B hc l s z hz N hN hNon D hD hC a e) hbx).trans hxy)
    have hy := (innerInComplement_isClosedEmbedding B hc l s z hz N hN hNon D hD hC a).injective he
    have hc0 := congrArg (fun q : LoopCircle × Ray => q.1) hy
    have ht0 := congrArg (fun q : LoopCircle × Ray => q.2.val) hy
    exact ⟨hbx.symm.trans (congrArg (fun q => b (r q)) hc0),ht0.symm⟩
  · rintro ⟨hx,hy⟩
    have hpair : y=(y.1,⟨0,by simp⟩) := Prod.ext rfl (Subtype.ext hy)
    rw [hx,hpair]
    exact halign y.1

/-- Literal ORIGINAL physical label, in the native Q and its actual
BoundaryRealization. No ambient-geodesic deduplication or arbitrary label. -/
theorem physicalCircle_preimage
    (j : Fin (Q).model.boundaries) :
    (H) ⁻¹' indexedCircle (PhysicalBoundary.actualPhysicalCircleSystem B hc l s z hz N hN hNon) j =
      (Q).model.curves.trace ((Q).boundary.curve j) := by
  rw [← PhysicalBoundary.primitiveCircle_range]
  ext p
  constructor
  · rintro ⟨t,ht⟩
    change (H) ((primitiveLoop (Q).model ((Q).boundary.curve j)).circleMap t) = (H) p at ht
    exact ⟨t,(H).injective ht⟩
  · rintro ⟨t,ht⟩
    refine ⟨t,?_⟩
    change (H) ((primitiveLoop (Q).model ((Q).boundary.curve j)).circleMap t) = (H) p
    exact congrArg (H) ht

end WP.V5.Stage1.TraceModels
