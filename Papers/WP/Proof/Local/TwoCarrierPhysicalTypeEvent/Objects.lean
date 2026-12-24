import Papers.WP.Proof.Local.TwoCarrierTypedSupport.Source

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal BigOperators
namespace WP.V5.Stage1.PairTypeEvent
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance bareTypesDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance bareTypesFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) {W : ℝ}

open WP.V5.Stage1.PhysicalPairCut

open WP.V5.Stage1.PairTypedChild WP.V5.Stage1.PairTypedSupport WP.V5.Stage1.PairFixedTypes
open WP.V5.Local.CutSlot

/-- Window/test-INDEPENDENT original physical pair types. A witness is
one finite genuine simple cut, its two ordered actual component images,
full original edge incidence and the literal genus/cusp/slot data.
There is no length, root-budget, activity, count or WP-law requirement. -/
def BarePhysicalPairType (k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)
    (P Q:SupportingPieceClassics B hc)(YZ:CarrierImage B hc P×CarrierImage B hc Q):Prop:=
  ∃(r:ℕ)(kappa:Fin r→Classes.Primitive l.group)(hi:Function.Injective kappa)
    (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
      (Ico 0 (Classes.length l.group (kappa i))))
    (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j))),
    ∃roots:Fin 2→Fin (cutData B hc l kappa hi hs hd beta).components,
      Function.Injective roots ∧
      (∀e:Fin r,∃b:Fin 2,∃i:Fin 2,(cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=roots i) ∧
      Matches (cutData B hc l kappa hi hs hd beta) roots typeGenus typeCusps ∧
      Fintype.card (CarrierSide (cutData B hc l kappa hi hs hd beta) (roots 0))=k1 ∧
      Fintype.card (CarrierSide (cutData B hc l kappa hi hs hd beta) (roots 1))=k2 ∧
      (YZ.1.val=childImage B hc l beta kappa hi hs hd (roots 0) ∧
        YZ.2.val=childImage B hc l beta kappa hi hs hd (roots 1))

/-- Removing only the visible short-window/root-cap restrictions gives
an actual geometric type witness, independent of any frame test. -/
theorem represented_implies_bare (M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)
    (P Q:SupportingPieceClassics B hc)(YZ:CarrierImage B hc P×CarrierImage B hc Q)
    (hType:TypedRepresentedPhysicalPair (W:=W) B hc l beta M k1 k2 typeGenus typeCusps P Q YZ):
    BarePhysicalPairType B hc l beta k1 k2 typeGenus typeCusps P Q YZ:=by
  obtain ⟨F,roots,hImages,hCond⟩:=hType
  exact ⟨F.val.card,nativeEdges B hc l F.val,nativeEdges_injective B hc l F.val,
    nativeEdges_simple B hc l F.val F.property.2.1,nativeEdges_disjoint B hc l F.val F.property.2.2,
    roots.val,roots.property.1,roots.property.2.2,hCond.1,hCond.2.2.1,hCond.2.2.2,hImages⟩

end WP.V5.Stage1.PairTypeEvent
