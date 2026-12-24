import Papers.WP.Proof.Local.CarrierPatternReconstruction.Allocations
import Papers.WP.Proof.Local.CutSlot.Twists

/-! Complete boundary-length transport for the SAME reconstructed cut.
This is a literal finite boundary bijection, not a G.Moduli measure map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped Classical BigOperators
namespace WP.V5.CarrierRecords
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.Critical
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)
  (hExterior : ∃i:Fin k,oppositeVertex D c lab i≠c)
  (hConnected:D.ConnectedWithin Finset.univ)
  (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)

/-- The actual half-edge map uses exactly the chosen original root germ. -/
def rawPhysicalHalfEdge (q:(recovered D c lab hExterior).Edge×Fin 2) : Fin r×Fin 2 :=
  (physicalEdgeEquiv D c lab hExterior hStar q.1,
    if rawFlip D c lab hExterior q.1 then q.2.rev else q.2)

/-- BOTH labelled loop germs agree with the original complete labelling. -/
theorem rawPhysical_pair (s:Pair (recovered D c lab hExterior)) (b:Fin 2) :
    rawPhysicalHalfEdge D c lab hExterior hStar (Sum.inl s,b)=
      (lab (pairLab (recovered D c lab hExterior) s b).val).val := by
  have he (a:Fin 2):edgeOf D c lab (pairLab (recovered D c lab hExterior) s a).val=
      physicalEdgeEquiv D c lab hExterior hStar (Sum.inl s):=
    physicalEdgeEquiv_pair_mem D c lab hExterior hStar s (pairLab_mem _ s a)
  have hf:Function.Injective (fun a:Fin 2=>(lab (pairLab (recovered D c lab hExterior) s a).val).val.2):=by
    intro a d had
    apply pairLab_injective (recovered D c lab hExterior) s
    apply lab.injective
    apply Subtype.ext
    exact Prod.ext ((he a).trans (he d).symm) had
  have hr:(lab (pairLab (recovered D c lab hExterior) s 1).val).val.2=
      (lab (pairLab (recovered D c lab hExterior) s 0).val).val.2.rev:=by
    have hn:=hf.ne (show (1:Fin 2)≠0 by decide)
    apply Fin.ext
    have h0:=(lab (pairLab (recovered D c lab hExterior) s 0).val).val.2.isLt
    have h1:=(lab (pairLab (recovered D c lab hExterior) s 1).val).val.2.isLt
    have hnval:(lab (pairLab (recovered D c lab hExterior) s 1).val).val.2.val≠
        (lab (pairLab (recovered D c lab hExterior) s 0).val).val.2.val:=by
      intro hh
      exact hn (Fin.ext hh)
    simp only [Fin.val_rev]
    omega
  apply Prod.ext (he b).symm
  by_cases hb:b=0
  · subst b
    exact flip_zero D c lab hExterior (Sum.inl s)
  · have hb1:b=1:=by omega
    subst b
    exact (flip_one D c lab hExterior (Sum.inl s)).trans hr.symm

/-- Exact raw-side identity for EVERY original slot, including both sides
of every self-pair. This is stronger than matching physical lengths alone. -/
theorem complete_root_labels (i:Fin k) :
    rawPhysicalHalfEdge D c lab hExterior hStar ((rawLab (recovered D c lab hExterior) i).val)=
      (lab i).val := by
  by_cases hp:∃s∈(recovered D c lab hExterior).pairs,i∈s
  · obtain ⟨s,hs,hi⟩:=hp
    obtain ⟨b,hb⟩:=pairLab_surjective (recovered D c lab hExterior) ⟨s,hs⟩ hi
    rw [←hb,rawLab_pair]
    exact rawPhysical_pair D c lab hExterior hStar ⟨s,hs⟩ b
  · have hi:i∈(recovered D c lab hExterior).externalSlots:=by
      simp only [SlotPattern.externalSlots,Finset.mem_sdiff,Finset.mem_univ,true_and]
      intro hx
      obtain ⟨s,hs,his⟩:=Finset.mem_biUnion.mp hx
      exact hp ⟨s,hs,his⟩
    let e:{i:Fin k //i∈(recovered D c lab hExterior).externalSlots}:=⟨i,hi⟩
    rw [rawLab_external (recovered D c lab hExterior) e]
    exact Prod.ext rfl (flip_zero D c lab hExterior (Sum.inr e))

/-- Edge reindexing retains original cusps and BOTH physical edge sides. -/
def reindexedBoundaryEquiv (v:Fin D.components) :
    (actualReindexed D c lab hExterior hStar).Boundary v≃D.Boundary v :=
  Equiv.sumCongr (Equiv.refl _)
    ((Equiv.prodCongr (edgeIndexEquiv D c lab hExterior hStar) (Equiv.refl (Fin 2))).subtypeEquiv (by
      intro q
      rfl))

/-- The full source boundary is matched to the SAME actual boundary. -/
def physicalBoundaryEquiv (v:Fin (Fintype.card (Vertex (recovered D c lab hExterior)))) :
    ((skeleton (recovered D c lab hExterior)).cutData
      (genusData D c lab hExterior hConnected hStar) (cuspData D c lab hExterior hConnected hStar)).Boundary v≃
    D.Boundary (vertexIndexEquiv D c lab hExterior hConnected hStar v) :=
  ((fullCutIsomorphism D c lab hExterior hConnected hStar).boundaryEquiv v).trans
    (reindexedBoundaryEquiv D c lab hExterior hStar _)

def physicalBoundaryIndexEquiv (v:Fin (Fintype.card (Vertex (recovered D c lab hExterior)))) :
    Fin (((skeleton (recovered D c lab hExterior)).cutData
      (genusData D c lab hExterior hConnected hStar) (cuspData D c lab hExterior hConnected hStar)).boundaryCount v)≃
    Fin (D.boundaryCount (vertexIndexEquiv D c lab hExterior hConnected hStar v)) :=
  (Fintype.equivFin _).symm.trans ((physicalBoundaryEquiv D c lab hExterior hConnected hStar v).trans
    (Fintype.equivFin _))

/-- Exact complete boundary-vector identity. It does not assume boundary
length matching or identify an arbitrary weak native model by same image. -/
theorem physical_boundary_lengths
    (x:Fin r→ℝ) (v:Fin (Fintype.card (Vertex (recovered D c lab hExterior)))) :
    D.boundaryLengths x (vertexIndexEquiv D c lab hExterior hConnected hStar v) ∘
      physicalBoundaryIndexEquiv D c lab hExterior hConnected hStar v=
    ((skeleton (recovered D c lab hExterior)).cutData
      (genusData D c lab hExterior hConnected hStar) (cuspData D c lab hExterior hConnected hStar)).boundaryLengths
        (x ∘ edgeIndexEquiv D c lab hExterior hStar) v := by
  funext i
  have hi : (Fintype.equivFin (D.Boundary (vertexIndexEquiv D c lab hExterior hConnected hStar v))).symm
      (physicalBoundaryIndexEquiv D c lab hExterior hConnected hStar v i)=
      physicalBoundaryEquiv D c lab hExterior hConnected hStar v
        ((Fintype.equivFin _).symm i) :=
    (Fintype.equivFin _).symm_apply_apply _
  simp only [Function.comp_apply,MulticurveCutData.boundaryLengths,hi]
  generalize (Fintype.equivFin (((skeleton (recovered D c lab hExterior)).cutData
      (genusData D c lab hExterior hConnected hStar) (cuspData D c lab hExterior hConnected hStar)).Boundary v)).symm i=b
  cases b with
  | inl b=>rfl
  | inr b=>rfl

/-- SAME actual root slots, including BOTH slots of every loop. -/
theorem physical_slot_lengths (x:Fin r→ℝ) (i:Fin k) :
    (recovered D c lab hExterior).slotLengths
      (fun e=>x (physicalEdgeEquiv D c lab hExterior hStar e)) i=x (edgeOf D c lab i) :=
  CutSlot.slotLengths_eq D c lab hExterior x i

/-- Full physical twist periods, once per ACTUAL edge. -/
theorem physical_twistJacobian (x:Fin r→ℝ) :
    (recovered D c lab hExterior).twistJacobian
      (fun e=>x (physicalEdgeEquiv D c lab hExterior hStar e))=∏e:Fin r,x e :=
  CutSlot.twistJacobian_eq D c lab hExterior hStar x
end WP.V5.CarrierRecords
