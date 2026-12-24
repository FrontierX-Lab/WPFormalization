import Papers.WP.Proof.Local.TwoCarrierTypedSupport.Objects
import Papers.WP.Proof.Local.GlobalPairWindows.Eligibility

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.PairTypedSupport
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CutSupport WP.V5.WindowRecords WP.V5.CutComponentFamily WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
local instance typedReindexDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance typedReindexFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r m : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (kappa : Fin r→Classes.Primitive l.group) (hi : Function.Injective kappa)
  (hs : ∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
  (tau : Fin m→Classes.Primitive l.group) (ti : Function.Injective tau)
  (ts : ∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (tau i)).axis)
    (Ico 0 (Classes.length l.group (tau i))))
  (td : ∀i j,i≠j→Disjoint (Classes.trace l.group (tau i)) (Classes.trace l.group (tau j)))
  (he : MarkedCut.orderedCut l.group kappa=MarkedCut.orderedCut l.group tau)

open WP.V5.Stage1.GlobalPairWindows WP.V5.Stage1.PairTypedChild WP.V5.Stage1.PairFixedTypes
open WP.V5.Local.TupleIntegral WP.V5.Local.CutSlot

/-- The individual original cusp count follows from equality of the
ENTIRE actual piece under a reorder of the SAME geometric cut. -/
theorem cusp_count_same_cut (c:Fin (cutData B hc l kappa hi hs hd beta).components):
    cuspCount (cutData B hc l kappa hi hs hd beta) c=
      cuspCount (cutData B hc l tau ti ts td beta)
        (rootEquiv B hc l beta kappa hi hs hd tau ti ts td he c):=by
  simpa only [cuspCount_eq,WP.Critical.CutGraphData.cuspCount] using
    (pieceAt_cusps B hc l kappa hi hs hd beta c).symm.trans
    ((congrArg (fun Q:IntrinsicPiece B=>Q.model.cusps)
      (pieceAt_rootEquiv B hc l beta kappa hi hs hd tau ti ts td he c)).trans
        (pieceAt_cusps B hc l tau ti ts td beta _))

/-- Both actual sides of every loop or seam count through the complete
boundary labelling; no edge-order or unlabelled-cardinality shortcut. -/
theorem slot_degree_same_cut (c:Fin (cutData B hc l kappa hi hs hd beta).components):
    Fintype.card (CarrierSide (cutData B hc l kappa hi hs hd beta) c)=
      Fintype.card (CarrierSide (cutData B hc l tau ti ts td beta)
        (rootEquiv B hc l beta kappa hi hs hd tau ti ts td he c)):=by
  have hD:Fintype.card (CarrierSide (cutData B hc l kappa hi hs hd beta) c)=
      (pieceAt B hc l kappa hi hs hd beta c).model.boundaries:=by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (halfSideEquiv B hc l kappa hi hs hd beta c)).symm
  have hE:Fintype.card (CarrierSide (cutData B hc l tau ti ts td beta)
        (rootEquiv B hc l beta kappa hi hs hd tau ti ts td he c))=
      (pieceAt B hc l tau ti ts td beta (rootEquiv B hc l beta kappa hi hs hd tau ti ts td he c)).model.boundaries:=by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (halfSideEquiv B hc l tau ti ts td beta _)).symm
  exact hD.trans ((congrArg (fun Q:IntrinsicPiece B=>Q.model.boundaries)
    (pieceAt_rootEquiv B hc l beta kappa hi hs hd tau ti ts td he c)).trans hE.symm)

/-- Actual ordered type, both slot degrees and eligibility transport
through the SAME geometric cut, before tests or WP integration. -/
theorem condition_same_cut (M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)
    (roots:Fin 2→Fin (cutData B hc l kappa hi hs hd beta).components):
    Condition (cutData B hc l kappa hi hs hd beta) M k1 k2 typeGenus typeCusps roots↔
      Condition (cutData B hc l tau ti ts td beta) M k1 k2 typeGenus typeCusps
        (fun i=>rootEquiv B hc l beta kappa hi hs hd tau ti ts td he (roots i)):=by
  have hg(i:Fin 2): (cutData B hc l kappa hi hs hd beta).genus (roots i)=
      (cutData B hc l tau ti ts td beta).genus
        (rootEquiv B hc l beta kappa hi hs hd tau ti ts td he (roots i)):=
    (genus_rootEquiv B hc l beta kappa hi hs hd tau ti ts td he (roots i)).symm
  have hcu:=cusp_count_same_cut B hc l beta kappa hi hs hd tau ti ts td he
  have hslot:=slot_degree_same_cut B hc l beta kappa hi hs hd tau ti ts td he
  have hm:Matches (cutData B hc l kappa hi hs hd beta) roots typeGenus typeCusps↔
      Matches (cutData B hc l tau ti ts td beta)
        (fun i=>rootEquiv B hc l beta kappa hi hs hd tau ti ts td he (roots i)) typeGenus typeCusps:=by
    simp only [Matches,hg,hcu]
  have heP:=pair_eligible_rootEquiv B hc l beta kappa hi hs hd tau ti ts td he M roots
  simp only [Condition,hm,heP,hslot]

end WP.V5.Stage1.PairTypedSupport
