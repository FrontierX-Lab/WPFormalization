import Papers.WP.Proof.Geometry.ActualTraceComponents.ModelTransport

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
local instance cuspLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance cuspLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "R" => RNRegion.nativeRegion B hc l s z hz N hN hNon D
local notation "J" => nativeGraph B hc l s z hz N hN hNon
local notation "H" => RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon

local notation "V" => ExteriorConsequences.actualCycleComponent B hc l s z hz N hN hNon D
local notation "E" => RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D
/-- OWN exact alignment of the actual full cusp model's zero circle
with the original inward collar. The generic reparametrization theorem is
used only in the SAME Type0 actual core coordinates. -/
theorem cusp_zero_alignment
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N)
    (e : (LoopCircle × Ici (0 : ℝ)) ≃ₜ closure (V hD a))
    (hzero : Set.range (fun t : LoopCircle => (e (t,⟨0,by simp⟩)).val) =
      indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a)) :
    ∃ r : LoopCircle ≃ₜ LoopCircle, ∀ t,
      outerModelInComplement B hc l s z hz N hN hNon D hD hC a e (r t,⟨0,by simp⟩) =
        innerInComplement B hc l s z hz N hN hNon D hD hC a (t,⟨0,by simp⟩) := by
  let f : C(LoopCircle,Space K C) := ⟨fun t =>
    (H) (innerCollar B hc l s z hz N hN hNon D hD hC a (t,⟨0,by simp⟩)),
    (H).continuous.comp ((innerCollar B hc l s z hz N hN hNon D hD hC a).continuous.comp (by fun_prop))⟩
  let g : C(LoopCircle,Space K C) := ⟨fun t => (e (t,⟨0,by simp⟩)).val,
    continuous_subtype_val.comp (e.continuous.comp (by fun_prop))⟩
  have hf : Function.Injective f := by
    intro t u h
    have h0 := (H).injective h
    have h1 := (innerInComplement_isClosedEmbedding B hc l s z hz N hN hNon D hD hC a).injective
      (Subtype.ext h0)
    exact congrArg Prod.fst h1
  have hg : Function.Injective g := by
    intro t u h
    exact congrArg Prod.fst (e.injective (Subtype.ext h))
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

/-- The FULL adopted relative cusp model and the actual inward ray instantiate
the existing true CollarGluing theorem, giving the WHOLE assembled cylinder. -/
theorem cusp_tracePiece_homeomorph
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N)
    (h : RelativeCusp (V hD a)
      (indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a))) :
    Nonempty ((LoopCircle × ℝ) ≃ₜ tracePiece B hc l s z hz N hN hNon D hD hC a) := by
  obtain ⟨e,hpos,hzero⟩ := h
  obtain ⟨r,hr⟩ := cusp_zero_alignment B hc l s z hz N hN hNon D hD hC a e hzero
  let Rp := r.prodCongr (Homeomorph.refl (Ici (0 : ℝ)))
  let p := (outerModelInComplement B hc l s z hz N hN hNon D hD hC a e).comp ⟨Rp,Rp.continuous⟩
  let m := innerInComplement B hc l s z hz N hN hNon D hD hC a
  have hp : _root_.Topology.IsClosedEmbedding p :=
    (outerModelInComplement_isClosedEmbedding B hc l s z hz N hN hNon D hD hC a e).comp Rp.isClosedEmbedding
  have hm : _root_.Topology.IsClosedEmbedding m :=
    innerInComplement_isClosedEmbedding B hc l s z hz N hN hNon D hD hC a
  have hZero : ∀ t, p (t,⟨0,by simp⟩) = m (t,⟨0,by simp⟩) := hr
  have hcross : ∀ x y, p x = m y → x.1 = y.1 ∧ x.2.val = 0 ∧ y.2.val = 0 := by
    intro x y hxy
    have hx : x.2.val = 0 := by
      by_contra hne
      have hpositive : 0 < x.2.val := lt_of_le_of_ne x.2.property (Ne.symm hne)
      have hV : (e (r x.1,x.2)).val ∈ V hD a := hpos.subset ⟨(r x.1,x.2),hpositive,rfl⟩
      have ho : (p x).val ∈ outerPiece B hc l s z hz N hN hNon D hD a := by
        change (H) (p x).val ∈ V hD a
        rw [show (H) (p x).val = (e (r x.1,x.2)).val from
          outerModelInComplement_image B hc l s z hz N hN hNon D hD hC a e _]
        exact hV
      have hi : (m y).val ∈ R hD :=
        (innerCollar_range_subset B hc l s z hz N hN hNon D hD hC a ⟨y,rfl⟩).1
      exact outerPiece_subset_compl_region B hc l s z hz N hN hNon D hD a ho
        ((congrArg Subtype.val hxy).symm ▸ hi)
    have hxpair : x = (x.1,⟨0,by simp⟩) := Prod.ext rfl (Subtype.ext hx)
    have he : m (x.1,⟨0,by simp⟩) = m y := (hZero x.1).symm.trans (hxpair ▸ hxy)
    have hy := hm.injective he
    have hCircle := congrArg (fun q : LoopCircle × Ici (0 : ℝ) => q.1) hy
    have hRay := congrArg (fun q : LoopCircle × Ici (0 : ℝ) => q.2.val) hy
    exact ⟨hCircle,hx,hRay.symm⟩
  have hpRange : Set.range p = Set.range (outerModelInComplement B hc l s z hz N hN hNon D hD hC a e) := by
    ext q
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨Rp t,rfl⟩
    · rintro ⟨t,rfl⟩
      exact ⟨Rp.symm t,congrArg (outerModelInComplement B hc l s z hz N hN hNon D hD hC a e) (Rp.apply_symm_apply t)⟩
  have hUnion : Set.range p ∪ Set.range m =
      (Subtype.val : {q : (Q).model.surface.Point | q ∉ J} → (Q).model.surface.Point) ⁻¹'
        tracePiece B hc l s z hz N hN hNon D hD hC a := by
    rw [hpRange,outerModelInComplement_range,innerInComplement_range,← preimage_union,
      ← tracePiece_eq_closed_outer_union]
  exact ⟨(SupportFilling.gluedCollarHomeomorph p m hp hm hZero hcross).trans
    ((Homeomorph.setCongr hUnion).trans (complementSubsetHomeomorph J
      (tracePiece B hc l s z hz N hN hNon D hD hC a)
      (tracePiece_subset_complement B hc l s z hz N hN hNon D hD hC a)))⟩

end WP.V5.Stage1.TraceComponents
