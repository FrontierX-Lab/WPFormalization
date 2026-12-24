import Papers.WP.Proof.Local.CarrierPatternReconstruction.Outside

/-! Every recovered edge is matched bijectively to the SAME physical edge.
The two loop slots are retained; exterior edges have exactly one root germ. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped Classical BigOperators
namespace WP.V5.CarrierRecords
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)
  (hExterior : ∃i:Fin k,oppositeVertex D c lab i≠c)

/-- Reuse the canonical COMPLETE physical edge bijection. -/
def physicalEdgeEquiv
    (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c) :
    (recovered D c lab hExterior).Edge≃Fin r :=
  CutSlot.edgeEquiv D c lab hExterior hStar

@[simp] lemma physicalEdgeEquiv_external
    (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)
    (i:{i:Fin k //i∈(recovered D c lab hExterior).externalSlots}) :
    physicalEdgeEquiv D c lab hExterior hStar (Sum.inr i)=edgeOf D c lab i.val := rfl

/-- Original labelled pair slots agree with the SAME canonical physical edge. -/
theorem physicalEdgeEquiv_pair_mem
    (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)
    (s:Pair (recovered D c lab hExterior)) {i:Fin k} (hi:i∈s.val) :
    edgeOf D c lab i=physicalEdgeEquiv D c lab hExterior hStar (Sum.inl s) := by
  have hs : pairFiber D c lab ((selfPairEquiv D c lab).symm s).val=s.val :=
    congrArg Subtype.val ((selfPairEquiv D c lab).apply_symm_apply s)
  rw [←hs] at hi
  exact (mem_pairFiber D c lab _ i).mp hi

theorem physicalEdgeEquiv_loop_root
    (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)
    (s:Pair (recovered D c lab hExterior)) (b:Fin 2) :
    D.edgeVertex (physicalEdgeEquiv D c lab hExterior hStar (Sum.inl s),b)=c :=
  (mem_selfEdges D c _).mp ((selfPairEquiv D c lab).symm s).property b

/-- The original number of edges is recovered, without selecting a new
catalogue or dropping repeated boundary slots of a self-pair. -/
theorem physical_edge_count (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c) :
    r=k-(recovered D c lab hExterior).selfPairs := by
  have hc:=Fintype.card_congr (physicalEdgeEquiv D c lab hExterior hStar)
  rw [Fintype.card_fin] at hc
  exact hc.symm.trans (SlotPattern.edge_count _)
end WP.V5.CarrierRecords
