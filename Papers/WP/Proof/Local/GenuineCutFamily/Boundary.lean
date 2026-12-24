import Papers.WP.Proof.Local.GenuineCutFamily.Marked

/-! Literal deck-class transport. The actual primitive boundary generator
and the inherited PSL boundary axis are identified, before using the
ordinary marking's conjugacy labels. No equal-length replacement is made. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.ReindexedCut
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.Local.BorderedSource WP.V5.CutComponentFamily WP.V5.ActualCutFibre
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open FiniteCut ConvexDomain FiniteCut.OriginalBD FiniteCut.IntrinsicBoundary

/-- Exact inherited deck action, for the whole given native axis. -/
theorem projected_axis_deck (Gamma:SurfaceGroup) (l:SL2Lift Gamma.val.group)
    [IsCancelSMul l.group ℍ] (r:PrimitiveAxis (DeckGroup l.group) univ) :
    pslToIsometryHom ((CoreSL.axisToPSL Gamma l r).deck:PSL2)=(r.deck:DeckIsometry):=by
  apply IsometryEquiv.ext
  intro x
  change (l.equivalence ((deckEquiv l.group).symm r.deck):PSL2)•x=(r.deck:DeckIsometry) x
  rw [lift_action]
  change (deckEquiv l.group ((deckEquiv l.group).symm r.deck)).val x=(r.deck:DeckIsometry) x
  rw [MulEquiv.apply_symm_apply]

/-- Actual target-subgroup conjugacy becomes the same class in the given
source surface, using genuine subgroup membership. -/
theorem sameBoundary_of_pslConjugate (S:QuotientSurface.{u}) (Gamma:SurfaceGroup)
    (hSub:Gamma.val.group ≤ sourceDeck S) (q g:Deck Gamma) (b:S.Γ)
    (hb:(b:DeckIsometry)=pslToIsometryHom (g:PSL2)) (he:pslConjugateOrInverse q g) :
    SameBoundaryDeckClass S (b:DeckIsometry) (q:PSL2):=by
  obtain ⟨d,hd|hd⟩:=he
  · let dS:S.Γ:=⟨pslToIsometryHom (d:PSL2),hSub d.property⟩
    refine ⟨dS,Or.inl ?_⟩
    exact hb.trans (by
      simpa only [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv] using
        congrArg (fun z:Deck Gamma=>pslToIsometryHom (z:PSL2)) hd)
  · let dS:S.Γ:=⟨pslToIsometryHom (d:PSL2),hSub d.property⟩
    refine ⟨dS,Or.inr ?_⟩
    exact hb.trans (by
      simpa only [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv] using
        congrArg (fun z:Deck Gamma=>pslToIsometryHom (z:PSL2)) hd)

variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance boundaryRelabelDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance boundaryRelabelFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F:Finset (Classes.Primitive l.group))
  (hs:∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z:ℍ) (hz:z∈cutOpen l.group F)

local instance boundaryComponentFree : IsCancelSMul (componentLift B h l F z).group ℍ:=
  inferInstanceAs (IsCancelSMul (pieceGroup l.group F z) ℍ)

theorem native_boundary_deck (j:Fin (borderedGeometry l.group F z hz
    (source_lift_finite_area B.surface hc l) hs hd).boundaries) :
    pslToIsometryHom (((nativeBoundary B hc h l F hs hd z hz).axis j).deck:PSL2)=
      (((borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd).curves.representative
        ((boundaryRealization l.group F z hz (source_lift_finite_area B.surface hc l) hs hd).curve j)).deck:DeckIsometry):=by
  change pslToIsometryHom ((CoreSL.axisToPSL _ (componentLift B h l F z)
    (cutBoundaryAxis l.group F hs hd z hz (boundaryOrder B hc l F hs hd z hz j))).deck:PSL2)=_
  rw [projected_axis_deck]
  unfold cutBoundaryAxis
  rw [boundaryAxis_class B hc l F hs hd z hz j]
  rfl
end WP.V5.ReindexedCut
