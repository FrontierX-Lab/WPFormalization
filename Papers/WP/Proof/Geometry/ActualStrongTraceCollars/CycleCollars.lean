import Papers.WP.Proof.Geometry.ActualStrongTraceCollars.NativeGraph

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
local instance cycleLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance cycleLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "R" => RNRegion.nativeRegion B hc l s z hz N hN hNon D
local notation "J" => nativeGraph B hc l s z hz N hN hNon

/-- The literal original boundary-cycle labels and once-circle maps are
used, rather than a newly chosen finite end catalogue. -/
theorem native_cycle_spine_collars
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) :
    ∃ E : ((D.rotation.BoundaryCycle N × LoopCircle) × Ici (0 : ℝ)) ≃ₜ
        {p : (R hD) | p.val ∉ J},
      ∀ a t, (E ((a,t),⟨0,by simp⟩)).val.val =
        (RNRegion.cycleBoundaryHomeomorph B hc l s z hz N hN hNon D hD (a,t)).val.val := by
  obtain ⟨E,hE⟩ := native_spine_collars B hc l s z hz N hN hNon D hD hC
  let A := RNRegion.nativeBoundaryHomeomorph B hc l s z hz N hN hNon D hD
  let Cc := RNRegion.cycleBoundaryHomeomorph B hc l s z hz N hN hNon D hD
  let W := Cc.trans A.symm
  refine ⟨(W.prodCongr (Homeomorph.refl (Ici (0 : ℝ)))).trans E,?_⟩
  intro a t
  change (E (W (a,t),⟨0,by simp⟩)).val.val = (Cc (a,t)).val.val
  calc
    _ = (A (W (a,t))).val.val := congrArg Subtype.val (hE _)
    _ = (Cc (a,t)).val.val := congrArg (fun p => p.val.val) (A.apply_symm_apply (Cc (a,t)))

/-- A chosen genuine collar from the preceding proved existence, retaining
THIS D and its original cycle labels. No frozen neighborhood is redefined. -/
def nativeCycleSpineHomeomorph
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) :
    ((D.rotation.BoundaryCycle N × LoopCircle) × Ici (0 : ℝ)) ≃ₜ
      {p : (R hD) | p.val ∉ J} :=
  (native_cycle_spine_collars B hc l s z hz N hN hNon D hD hC).choose

theorem nativeCycleSpineHomeomorph_zero
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) (t : LoopCircle) :
    (nativeCycleSpineHomeomorph B hc l s z hz N hN hNon D hD hC ((a,t),⟨0,by simp⟩)).val.val =
      (RNRegion.cycleBoundaryHomeomorph B hc l s z hz N hN hNon D hD (a,t)).val.val :=
  (native_cycle_spine_collars B hc l s z hz N hN hNon D hD hC).choose_spec a t

/-- The full actual inward half-collar, including its original zero circle
and approaching the SAME removed graph at its infinite end. -/
def innerCollar
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) :
    C(LoopCircle × Ici (0 : ℝ),(Q).model.surface.Point) where
  toFun p := (nativeCycleSpineHomeomorph B hc l s z hz N hN hNon D hD hC ((a,p.1),p.2)).val.val
  continuous_toFun := continuous_subtype_val.comp (continuous_subtype_val.comp
    ((nativeCycleSpineHomeomorph B hc l s z hz N hN hNon D hD hC).continuous.comp (by fun_prop)))

/-- Every actual point of each half-collar is in the same RN and off its
same actual graph; no new omitted point or topological end is introduced. -/
theorem innerCollar_range_subset
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) :
    Set.range (innerCollar B hc l s z hz N hN hNon D hD hC a) ⊆ (R hD) \ J := by
  rintro _ ⟨p,rfl⟩
  exact ⟨(nativeCycleSpineHomeomorph B hc l s z hz N hN hNon D hD hC ((a,p.1),p.2)).val.property,
    (nativeCycleSpineHomeomorph B hc l s z hz N hN hNon D hD hC ((a,p.1),p.2)).property⟩

/-- Distinct ORIGINAL cycles give disjoint whole inward half-collars. -/
theorem innerCollar_ranges_disjoint
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) {a b : D.rotation.BoundaryCycle N} (hab : a ≠ b) :
    Disjoint (Set.range (innerCollar B hc l s z hz N hN hNon D hD hC a))
      (Set.range (innerCollar B hc l s z hz N hN hNon D hD hC b)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
  have he := (nativeCycleSpineHomeomorph B hc l s z hz N hN hNon D hD hC).injective
    (Subtype.ext (Subtype.ext hq))
  exact hab (congrArg (fun p => p.1.1) he).symm

/-- The inward half-collars cover ALL of the same RN minus the SAME graph. -/
theorem innerCollar_ranges_iUnion
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) :
    (⋃ a : D.rotation.BoundaryCycle N,
      Set.range (innerCollar B hc l s z hz N hN hNon D hD hC a)) = (R hD) \ J := by
  ext p
  constructor
  · intro hp
    obtain ⟨a,ha⟩ := mem_iUnion.mp hp
    exact innerCollar_range_subset B hc l s z hz N hN hNon D hD hC a ha
  · rintro ⟨hp,hpJ⟩
    let e := nativeCycleSpineHomeomorph B hc l s z hz N hN hNon D hD hC
    let q := e.symm ⟨⟨p,hp⟩,hpJ⟩
    refine mem_iUnion.mpr ⟨q.1.1,(q.1.2,q.2),?_⟩
    exact congrArg (fun x => x.val.val) (e.apply_symm_apply ⟨⟨p,hp⟩,hpJ⟩)

end WP.V5.Stage1.StrongTrace
