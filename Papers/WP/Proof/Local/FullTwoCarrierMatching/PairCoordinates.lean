import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyDecoder
import Papers.WP.Proof.Local.FullTwoCarrierMatching.TwoVertices
import Papers.WP.Proof.Local.CutSlot.Records

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox
variable {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)
 (lab:Fin k≃CarrierSide D c)(hAll:∀q:Fin r×Fin 2,D.edgeVertex q=c)

/-- Every original physical edge, including its two germs, is retained. -/
def allSelfEdges:Fin r≃{e//e∈selfEdges D c} where
  toFun e:=⟨e,(mem_selfEdges D c e).mpr (fun b=>hAll (e,b))⟩
  invFun:=Subtype.val
  left_inv _:=rfl
  right_inv _:=Subtype.ext rfl

/-- Actual edges are the literal pair blocks of the complete incidence pattern. -/
def completePairEquiv:Fin r≃EmptyPair (completePattern D c lab):=
  (allSelfEdges D c hAll).trans (selfPairEquiv D c lab)

def pairGermPermutation (e:Fin r):Fin 2≃Fin 2:=
  (emptyPairLab (completePattern D c lab) (completePairEquiv D c lab hAll e)).trans
    (pairFiberEquiv D c lab e ((mem_selfEdges D c e).mpr (fun b=>hAll (e,b))))

def completePairFlip (e:Fin r):Bool:=pairGermPermutation D c lab hAll e 0==1

/-- The selected pair enumeration differs from the ORIGINAL two germs by
exactly the recorded physical edge flip, with no extra orientation factor. -/
theorem completePair_coordinates (e:Fin r)(b:Fin 2):
    (lab (emptyPairLab (completePattern D c lab) (completePairEquiv D c lab hAll e) b).val).val=
      (e,if completePairFlip D c lab hAll e then b.rev else b) := by
  apply Prod.ext
  · have h:=(emptyPairLab (completePattern D c lab) (completePairEquiv D c lab hAll e) b).property
    change _∈pairFiber D c lab e at h
    exact (mem_pairFiber D c lab e _).mp h
  · change pairGermPermutation D c lab hAll e b=if completePairFlip D c lab hAll e then b.rev else b
    exact fin_two_equiv_is_flip (pairGermPermutation D c lab hAll e) b

def completeEdgeLab:Fin r≃Fin (Fintype.card (EmptyPair (completePattern D c lab))):=
  (completePairEquiv D c lab hAll).trans (Fintype.equivFin _)

variable {k1 k2:ℕ}(lab2:Fin (k1+k2)≃CarrierSide D c)
 (hEmpty:(completePattern D c lab2).blocks=∅)

/-- ONE original edge order and ONE pair-germ enumeration recover the exact
complete slot coordinate. This is the coordinate equality used by the b=0 decoder. -/
theorem emptyGermSlot_completeEdge (e:Fin r)(b:Fin 2):
    emptyGermSlotEquiv (completePattern D c lab2) hEmpty (completeEdgeLab D c lab2 hAll) (e,b)=
      (emptyPairLab (completePattern D c lab2) (completePairEquiv D c lab2 hAll e) b).val := by
  change emptySideSlot (completePattern D c lab2)
    (((Fintype.equivFin _).symm ((Fintype.equivFin _) (completePairEquiv D c lab2 hAll e))),b)=_
  rw [Equiv.symm_apply_apply]
  rfl

end WP.V5.Stage1.FullJointMatching
