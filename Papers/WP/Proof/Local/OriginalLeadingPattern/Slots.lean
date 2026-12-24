import Papers.WP.Proof.Local.OriginalLeadingPattern.Candidates

/-! Exact original labelled exterior slots on the singleton pattern. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.OriginalLeadingPattern
open Set WP.External WP.Critical WP.V5.Local WP.V5.SourceSlotRealization WP.V5.ExteriorSource
open WP.V5.Stage1.SkeletonSeries
variable {k:ℕ}(p:SlotPattern k)(hb:∀b∈p.blocks,b.card=1)

def blockSlot (b:Block p):Fin k := (Finset.card_eq_one.mp (hb b.val b.property)).choose
lemma block_eq_singleton (b:Block p):b.val={blockSlot p hb b}:=
 (Finset.card_eq_one.mp (hb b.val b.property)).choose_spec
lemma blockSlot_mem (b:Block p):blockSlot p hb b∈b.val:=by
 rw [block_eq_singleton p hb b];exact Finset.mem_singleton_self _

def blockSlotEquiv (hp:p.pairs=∅):Block p≃Fin k:=
 Equiv.ofBijective (blockSlot p hb) ⟨by
  intro b c he
  apply Subtype.ext
  rw [block_eq_singleton p hb b,block_eq_singleton p hb c,he],by
  intro i
  have hi:i∈p.externalSlots:=by simp only [SlotPattern.externalSlots,hp,Finset.biUnion_empty,Finset.sdiff_empty,Finset.mem_univ]
  let b:=blockOf p ⟨i,hi⟩
  have hm:i∈b.val:=blockOf_mem p ⟨i,hi⟩
  rw [block_eq_singleton p hb b] at hm
  exact ⟨b,(Finset.mem_singleton.mp hm).symm⟩⟩

def outsideSlotEquiv (hp:p.pairs=∅):
 {v:Fin (Fintype.card (Vertex p))//v∈Finset.univ.erase (root p)}≃Fin k:=
 (outsideBlockVertices p).symm.trans (blockSlotEquiv p hb hp)

lemma outsideSlot_outer (hp:p.pairs=∅)(b:Block p):
 outsideSlotEquiv p hb hp ⟨outer p b,Finset.mem_erase.mpr ⟨outer_ne_root p b,Finset.mem_univ _⟩⟩=
  blockSlot p hb b:=by
 change blockSlot p hb ((outsideBlockVertices p).symm ((outsideBlockVertices p) b))=_
 rw [Equiv.symm_apply_apply]

/-- Every physical coordinate of an exterior component is the SAME
original labelled slot length; all such components genuinely have one slot. -/
theorem exterior_physical_length (x:Fin (Fintype.card p.Edge)→ℝ)(b:Block p)
 (j:Fin ((skeleton p).degree (outer p b))):
 physicalLengths (skeleton p) x (outer p b) j=
 p.slotLengths (fun e=>x (edgeLab p e)) (blockSlot p hb b):=by
 let i:=blockSlot p hb b
 have hi:i∈p.externalSlots:=block_mem_external p b (blockSlot_mem p hb b)
 let side:{e:Fin (Fintype.card p.Edge)×Fin 2//(skeleton p).edgeVertex e=outer p b}:=
  ⟨(edgeLab p (Sum.inr ⟨i,hi⟩),1),by
   have he: blockOf p ⟨i,hi⟩=b:=blockOf_eq_of_mem p ⟨i,hi⟩ b (blockSlot_mem p hb b)
   exact (skeleton_external p ⟨i,hi⟩).2.trans (congrArg (outer p) he)⟩
 obtain ⟨t,ht⟩:=(sideLab (skeleton p) (outer p b)).surjective side
 have hd:(skeleton p).degree (outer p b)=1:=by rw [exterior_degree];exact hb b.val b.property
 have hj:j=t:=Fin.ext (by have hj:=j.isLt;have ht:=t.isLt;omega)
 unfold physicalLengths
 rw [hj,ht]
 change x (edgeLab p (Sum.inr ⟨i,hi⟩))=_
 unfold SlotPattern.slotLengths
 have hn:¬∃s∈p.pairs,i∈s:=by
  intro he
  obtain ⟨s,hs,his⟩:=he
  exact paired_not_external p ⟨s,hs⟩ his hi
 rw [dite_eq_right hn]

/-- Exterior vertices and their exact original slot indices, including the
full side-length dictionary, with no scalar equality used as geometry. -/
theorem outside_physical_length (hp:p.pairs=∅)(x:Fin (Fintype.card p.Edge)→ℝ)
 (v:{v:Fin (Fintype.card (Vertex p))//v∈Finset.univ.erase (root p)})
 (j:Fin ((skeleton p).degree v.val)):
 physicalLengths (skeleton p) x v.val j=
 p.slotLengths (fun e=>x (edgeLab p e)) (outsideSlotEquiv p hb hp v):=by
 obtain ⟨b,rfl⟩:=(outsideBlockVertices p).surjective v
 change physicalLengths (skeleton p) x (outer p b) j=
  p.slotLengths (fun e=>x (edgeLab p e))
   (blockSlot p hb ((outsideBlockVertices p).symm ((outsideBlockVertices p) b)))
 rw [Equiv.symm_apply_apply]
 exact exterior_physical_length p hb x b j

end WP.V5.OriginalLeadingPattern
