import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyReading
import Papers.WP.Proof.Local.CutEdgeReindex.LengthMeasure

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullPairSource
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox WP.V5.GenuineChildCut
open WP.V5.Stage1.FullJointMatching WP.V5.CutEdgeReindex
variable {r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(hEmpty:p.blocks=∅)

/-- Literal independent edge lengths on the same complete pair partition. -/
def emptyFirstSourceLengths (y:PositiveLengths (Fintype.card (EmptyPair p))):PositiveLengths k1:=
  ⟨fun i=>y.val ((Fintype.equivFin _) (((emptySlotEquiv p hEmpty).symm (Fin.castAdd k2 i)).1)),
    fun _i=>y.property _⟩

def emptySecondSourceLengths (y:PositiveLengths (Fintype.card (EmptyPair p))):PositiveLengths k2:=
  ⟨fun i=>y.val ((Fintype.equivFin _) (((emptySlotEquiv p hEmpty).symm (Fin.natAdd k1 i)).1)),
    fun _i=>y.property _⟩

/-- The original physical coordinate on each edge is recovered from the
stored whole pair/germ equivalence, with no duplicate seam variable. -/
theorem empty_inverse_first_edge
    (e:Fin r≃Fin (Fintype.card (EmptyPair p)))(i:Fin (k1+k2)):
    ((@emptyGermSlotEquiv r k1 k2 p hEmpty e).symm i).1=
      e.symm ((Fintype.equivFin _) (((emptySlotEquiv p hEmpty).symm i).1)):=rfl

variable {n:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)
 (M:EmptyMatching D c d p hEmpty)

/-- Genuine first-root source vector, on the SAME physical x array. -/
theorem empty_first_source_vector (x:PositiveLengths r):
    (emptyFirstSourceLengths p hEmpty (positiveLengthEquiv M.2.1.symm x)).val=
      fun i=>x.val (edgeOf D c (emptyPhysicalFirst D c d p hEmpty M) i):=by
  funext i
  have h:=congrArg Prod.fst
    (congrArg Subtype.val (emptyPhysicalFirst_transport D c d p hEmpty M i))
  change (emptyPhysicalFirst D c d p hEmpty M i).val.1=
    ((@emptyGermSlotEquiv r k1 k2 p hEmpty M.2.1).symm (Fin.castAdd k2 i)).1 at h
  exact (congrArg x.val h).symm

/-- Genuine second-root source vector shares the same original edge x. -/
theorem empty_second_source_vector (x:PositiveLengths r):
    (emptySecondSourceLengths p hEmpty (positiveLengthEquiv M.2.1.symm x)).val=
      fun i=>x.val (edgeOf D d (emptyPhysicalSecond D c d p hEmpty M) i):=by
  funext i
  have h:=congrArg Prod.fst
    (congrArg Subtype.val (emptyPhysicalSecond_transport D c d p hEmpty M i))
  change (emptyPhysicalSecond D c d p hEmpty M i).val.1=
    ((@emptyGermSlotEquiv r k1 k2 p hEmpty M.2.1).symm (Fin.natAdd k1 i)).1 at h
  exact (congrArg x.val h).symm

/-- Exact original physical Jacobian ONCE, even with shared seams. -/
theorem empty_original_jacobian_once (x:PositiveLengths r):
    (∏e:Fin (Fintype.card (EmptyPair p)),(positiveLengthEquiv M.2.1.symm x).val e)=
      ∏e:Fin r,x.val e:=Equiv.prod_comp M.2.1.symm x.val

end WP.V5.Stage1.FullPairSource
