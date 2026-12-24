import Papers.WP.Proof.Local.OriginalLeadingPattern.Discrete
import Papers.WP.Proof.Local.GlobalPatternAllocation.CuspLabels

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.OriginalLeadingPattern
open Set WP.External WP.Critical WP.V5.Local WP.V5.SourceSlotRealization WP.V5.ExteriorSource
open WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.ProfileNonleading WP.V5.Stage1.ProfileCover
open WP.V5.Stage1.CarrierCut WP.V5.Stage1.CutClassified
variable {k:ℕ}(p:SlotPattern k)

lemma source_internal_edges_empty (hp:p.pairs=∅):
 (skeleton p).emptyCuspData.internalEdges {root p}=∅:=by
 apply Finset.eq_empty_iff_forall_notMem.mpr
 intro e he
 obtain ⟨s,rfl⟩:=(edgeLab p).surjective e
 cases s with
 | inl t=>rw [hp] at t;exact Finset.notMem_empty _ t.property
 | inr i=>
   have h1:((skeleton p).edgeVertex (edgeLab p (Sum.inr i),1))=root p:=
    Finset.mem_singleton.mp (Finset.mem_filter.mp he).2.2
   exact outer_ne_root p (blockOf p i) ((skeleton_external p i).2.symm.trans h1)

lemma source_outside_degree_one (hb:∀b∈p.blocks,b.card=1)
 (v:Fin (Fintype.card (Vertex p)))(hv:v≠root p):(skeleton p).degree v=1:=by
 obtain ⟨w,hw⟩:=(vertexLab p).surjective v
 cases w with
 | inl u=>cases u;exact False.elim (hv hw.symm)
 | inr b=>
   rw [←hw]
   change (skeleton p).degree (outer p b)=1
   rw [exterior_degree]
   exact hb b.val b.property

lemma source_block_count (hp:p.pairs=∅)(hb:∀b∈p.blocks,b.card=1):p.blocks.card=k:=by
 have hh:=CutSlot.exterior_degree_sum p
 have he:(∑b∈p.blocks,b.card)=p.blocks.card:=by
  calc
   _=∑_b∈p.blocks,1:=Finset.sum_congr rfl hb
   _=p.blocks.card:=by simp
 rw [he] at hh
 simpa only [SlotPattern.selfPairs,hp,Finset.card_empty,mul_zero,Nat.sub_zero] using hh

/-- Every ORIGINAL outside vertex is a candidate for the unique planar
singleton-block pattern; no exterior ordering or chosen root is assumed. -/
theorem source_outside_is_candidate (hp:p.pairs=∅)(hb:∀b∈p.blocks,b.card=1)
 (v:Fin (Fintype.card (Vertex p)))(hv:v≠root p):
 v∈leadingCandidates (skeleton p) {root p} (fun _=>0):=by
 let S:=skeleton p
 let U:Finset (Fin (Fintype.card (Vertex p))):={root p}
 let a:=parentGenus v 1
 have hd(w:Fin (Fintype.card (Vertex p)))(hw:w≠root p):S.degree w=1:=source_outside_degree_one p hb w hw
 have hs(w:Fin (Fintype.card (Vertex p))):slotCount (baseCut S a) w=S.degree w:=
  (degree_eq_base_slots S a w).symm
 have hOne(w:Fin (Fintype.card (Vertex p))):
  w∈oneCaps S U a↔w≠root p ∧ w≠v:=by
   simp only [oneCaps,degreeOneCaps,Finset.mem_filter,outsideVertices]
   change (w∈Finset.univ\{root p} ∧ a w=0 ∧ slotCount (baseCut S a) w=1)↔_
   rw [hs]
   by_cases hw:w=root p
   · simp only [hw,Finset.mem_sdiff,Finset.mem_univ,Finset.mem_singleton,true_and,ne_eq,not_true_eq_false,false_and]
   · rw [hd w hw]
     dsimp only [a,parentGenus]
     simp only [Finset.mem_sdiff,Finset.mem_univ,Finset.mem_singleton,true_and,hw,not_false_eq_true,true_and]
     by_cases he:w=v <;> simp_all
 have hOneSet:oneCaps S U a=(Finset.univ.erase (root p)).erase v:=by
  ext w
  rw [hOne]
  simp only [Finset.mem_erase,Finset.mem_univ,and_true]
  exact and_comm
 have hTwoSet:twoCaps S U a=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have hnot:w≠root p:=by
   simpa only [U,Finset.mem_singleton] using (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
  have hh:slotCount (baseCut S a) w=2:=(Finset.mem_filter.mp hw).2.2
  rw [hs,hd w hnot] at hh
  omega
 have hStableSet:stableOutside S U a={v}:=by
  ext w
  simp only [stableOutside,stableVertices,Finset.mem_filter,outsideVertices]
  change (w∈Finset.univ\{root p} ∧ WP.Stable (a w) (slotCount (baseCut S a) w))↔w∈({v}:Finset _)
  rw [hs]
  by_cases hw:w=root p
  · simp [hw,Ne.symm hv]
  · rw [hd w hw]
    dsimp only [a,parentGenus]
    simp only [Finset.mem_sdiff,Finset.mem_univ,Finset.mem_singleton,true_and,hw,not_false_eq_true,true_and]
    by_cases he:w=v <;> simp [he,WP.Stable]
 have hcard:(Finset.univ.erase (root p):Finset (Fin (Fintype.card (Vertex p)))).card=k:=by
  have he:=Finset.card_erase_add_one (Finset.mem_univ (root p))
  have hq:=source_vertex_count p
  rw [SlotPattern.exteriorCount,source_block_count p hp hb] at hq
  simp only [Finset.card_univ,Fintype.card_fin] at he
  omega
 have hvMem:v∈(Finset.univ.erase (root p):Finset _):=Finset.mem_erase.mpr ⟨hv,Finset.mem_univ _⟩
 have hcap:(oneCaps S U a).card+1=k:=by
  rw [hOneSet]
  exact (Finset.card_erase_add_one hvMem).trans hcard
 have hslots:carrierSlots S.emptyCuspData U=k:=by
  rw [carrierSlots_eq_sum,Finset.sum_singleton]
  dsimp only [S]
  simpa only [CutSkeleton.degree,CutGraphData.degree,slotCount,Fintype.card_subtype] using WP.V5.GlobalAllocation.source_root_degree p
 apply Finset.mem_filter.mpr
 refine ⟨Finset.mem_univ _,by simpa only [Finset.mem_singleton] using hv,?_⟩
 change OriginalLeading S U (fun _=>0) a
 unfold OriginalLeading
 refine ⟨by simp only [Finset.sum_const_zero],?_,?_,?_,?_⟩
 · rw [hTwoSet];rfl
 · rw [hStableSet];exact Finset.card_singleton _
 · exact congrArg Finset.card (source_internal_edges_empty p hp)
 · rw [hslots];dsimp only [U];rw [Finset.card_singleton];exact hcap.symm

/-- Complete leading-candidate catalogue in original vertex labels. -/
theorem source_candidates_eq_outside (hp:p.pairs=∅)(hb:∀b∈p.blocks,b.card=1):
 leadingCandidates (skeleton p) {root p} (fun _=>0)=Finset.univ.erase (root p):=by
 ext v
 constructor
 · intro hv
   exact Finset.mem_erase.mpr ⟨by simpa only [Finset.mem_singleton] using candidate_outside _ _ _ v hv,Finset.mem_univ _⟩
 · intro hv
   exact source_outside_is_candidate p hp hb v (Finset.mem_erase.mp hv).1

end WP.V5.OriginalLeadingPattern
