import Papers.WP.Proof.Local.FullTwoCarrierMatching.PairCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox

/-- The literal pair-germ coordinate map does not use the proof that the
exterior partition is empty. That proof is needed only for surjectivity. -/
def emptyGermSlotMap {r k:ℕ}(p:FullSlotPattern k)
    (e:Fin r≃Fin (Fintype.card (EmptyPair p)))(q:Fin r×Fin 2):Fin k:=
  (emptyPairLab p ((Fintype.equivFin _).symm (e q.1)) q.2).val

theorem emptyGermSlotEquiv_apply {r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))
    (hEmpty:p.blocks=∅)(e:Fin r≃Fin (Fintype.card (EmptyPair p)))(q:Fin r×Fin 2):
    @emptyGermSlotEquiv r k1 k2 p hEmpty e q=emptyGermSlotMap p e q:=rfl

variable {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)
 (lab:Fin k≃CarrierSide D c)(hAll:∀q:Fin r×Fin 2,D.edgeVertex q=c)

/-- Original complete incidence, with edge flip exactly once. -/
theorem completePairMap_coordinates (e:Fin r)(b:Fin 2):
    (lab (emptyGermSlotMap (completePattern D c lab) (completeEdgeLab D c lab hAll) (e,b))).val=
      (e,if completePairFlip D c lab hAll e then b.rev else b):=by
  change (lab (emptyPairLab (completePattern D c lab)
    ((Fintype.equivFin _).symm ((Fintype.equivFin _) (completePairEquiv D c lab hAll e))) b).val).val=_
  rw [Equiv.symm_apply_apply]
  exact completePair_coordinates D c lab hAll e b

end WP.V5.Stage1.FullJointMatching
