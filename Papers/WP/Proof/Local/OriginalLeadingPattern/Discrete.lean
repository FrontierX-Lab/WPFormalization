import Papers.WP.Proof.Local.OriginalLeadingPattern.Shape

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped Classical BigOperators
namespace WP.V5.OriginalLeadingPattern
open Set WP.V5.Local WP.V5.SourceSlotRealization
variable {k:ℕ}

/-- The unique original loop-free singleton-block pattern, with all k
physical labelled slots. Its existence requires the actual k>0. -/
def discretePattern (k:ℕ)(hk:0<k):SlotPattern k where
 pairs:=∅
 blocks:=Finset.univ.image (fun i:Fin k=>{i})
 pair_card:=by simp only [Finset.notMem_empty,IsEmpty.forall_iff,implies_true]
 hasExterior:=by
  refine ⟨{⟨0,hk⟩},Finset.mem_image.mpr ⟨⟨0,hk⟩,Finset.mem_univ _,rfl⟩⟩
 block_nonempty:=by
  intro b hb
  obtain ⟨i,_hi,rfl⟩:=Finset.mem_image.mp hb
  exact Finset.singleton_nonempty _
 pairs_disjoint:=by simp only [Finset.coe_empty,Set.pairwise_empty]
 blocks_disjoint:=by
  intro b hb c hc hbc
  obtain ⟨i,_hi,rfl⟩:=Finset.mem_image.mp hb
  obtain ⟨j,_hj,rfl⟩:=Finset.mem_image.mp hc
  apply Finset.disjoint_singleton.mpr
  intro he
  subst j
  exact hbc rfl
 pair_block_disjoint:=by simp only [Finset.notMem_empty,IsEmpty.forall_iff,implies_true]
 covers:=by
  ext i
  simp

/-- A finite partition whose every block is a singleton is exactly the
original labelled discrete partition, with no ordering or factorial choice. -/
theorem singleton_blocks_eq_discrete (p:SlotPattern k)(hp:p.pairs=∅)
 (hb:∀b∈p.blocks,b.card=1)(hk:0<k):p=discretePattern k hk:=by
 apply slotPattern_ext p (discretePattern k hk) hp
 change p.blocks=Finset.univ.image (fun i:Fin k=>{i})
 ext b
 constructor
 · intro h
   obtain ⟨i,hi⟩:=Finset.card_eq_one.mp (hb b h)
   exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi.symm⟩
 · intro h
   obtain ⟨i,_hi,rfl⟩:=Finset.mem_image.mp h
   have hc:=p.covers
   rw [hp] at hc
   simp only [Finset.biUnion_empty,Finset.empty_union] at hc
   have hi:i∈p.blocks.biUnion id:=by rw [hc];exact Finset.mem_univ _
   obtain ⟨b,hb',hib⟩:=Finset.mem_biUnion.mp hi
   obtain ⟨j,hj⟩:=Finset.card_eq_one.mp (hb b hb')
   rw [hj] at hib
   have he:i=j:=Finset.mem_singleton.mp hib
   simpa only [hj,←he] using hb'

/-- Actual exterior nonemptiness supplies k>0; k=0 never receives a
fabricated leading exterior pattern. -/
theorem pattern_order_pos (p:SlotPattern k):0<k:=by
 obtain ⟨b,hb⟩:=p.hasExterior
 obtain ⟨i,hi⟩:=p.block_nonempty b hb
 exact Nat.zero_lt_of_lt i.isLt

/-- Every leading source candidate has exactly the ONE source planar
singleton pattern, before all physical lengths/densities/tests. -/
theorem candidate_unique_original_pattern (p:SlotPattern k)(h:ℕ)
 (v:Fin (Fintype.card (Vertex p)))
 (hv:v∈WP.V5.Stage1.LeadingCandidates.leadingCandidates (skeleton p) {root p} (fun _=>h)):
 h=0 ∧ p=discretePattern k (pattern_order_pos p):=by
 obtain ⟨hh,hp,hb⟩:=candidate_original_shape p h v hv
 exact ⟨hh,singleton_blocks_eq_discrete p hp hb (pattern_order_pos p)⟩

end WP.V5.OriginalLeadingPattern
