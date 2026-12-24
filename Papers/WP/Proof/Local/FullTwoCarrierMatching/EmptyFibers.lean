import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyDecoder

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.V5.SourceUnbox
variable {r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(hEmpty:p.blocks=∅)
 (e:Fin r≃Fin (Fintype.card (EmptyPair p)))
local notation "N"=>@emptyGermSlotEquiv r k1 k2 p hEmpty e

def emptyEdgePair (f:Fin r):EmptyPair p:=(Fintype.equivFin _).symm (e f)

/-- Both original germs of a decoded edge belong to its literal stored pair. -/
theorem emptyGermSlot_pair (f:Fin r)(b:Fin 2):N (f,b)∈(emptyEdgePair p e f).val :=
  (emptyPairLab p (emptyEdgePair p e f) b).property

/-- The complete pair block is exactly the fibre of the original edge
coordinate, not merely a set of the same cardinality. -/
theorem empty_inverse_edge_iff (f:Fin r)(i:Fin (k1+k2)):
    ((N).symm i).1=f↔i∈(emptyEdgePair p e f).val := by
  constructor
  · intro h
    have hi:N (f,((N).symm i).2)=i:=by
      rw [←h]
      exact (N).apply_symm_apply i
    rw [←hi]
    exact emptyGermSlot_pair p hEmpty e f _
  · intro hi
    obtain ⟨b,hb⟩:=(emptyPairLab p (emptyEdgePair p e f)).surjective ⟨i,hi⟩
    have hg:N (f,b)=i:=congrArg Subtype.val hb
    have h:=congrArg (N).symm hg
    rw [Equiv.symm_apply_apply] at h
    exact (congrArg Prod.fst h).symm

/-- All original stored pairs occur exactly once as physical edges. -/
theorem emptyEdgePair_bijective:Function.Bijective (emptyEdgePair p e):=
  ((e.trans (Fintype.equivFin _).symm).bijective)

end WP.V5.Stage1.FullJointMatching
