import Papers.WP.Proof.Combinatorics.LeadingCandidates.Degrees
import Papers.WP.Proof.Local.ExteriorAllocation.Vertices

/-! A leading candidate on the ORIGINAL one-carrier pattern forces a
planar carrier and the full discrete singleton exterior pattern. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.OriginalLeadingPattern
open Set WP.External WP.Critical WP.V5.Local WP.V5.SourceSlotRealization WP.V5.ExteriorSource
open WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.ProfileNonleading
variable {k:ℕ}(p:SlotPattern k)(h:ℕ)

/-- Planarity follows from the original candidate condition. -/
theorem candidate_carrier_genus_zero (v:Fin (Fintype.card (Vertex p)))
 (hv:v∈leadingCandidates (skeleton p) {root p} (fun _=>h)):h=0:=by
 have hz:=(Finset.mem_filter.mp hv).2.2.1
 simpa only [Finset.sum_singleton] using hz

/-- Every actual self-pair would be an internal source edge, contradicting
original leading status. No loop is silently discarded. -/
theorem candidate_pairs_empty (v:Fin (Fintype.card (Vertex p)))
 (hv:v∈leadingCandidates (skeleton p) {root p} (fun _=>h)):p.pairs=∅:=by
 have hc:=(Finset.mem_filter.mp hv).2.2.2.2.2.1
 have he:((skeleton p).emptyCuspData.internalEdges {root p})=∅:=Finset.card_eq_zero.mp hc
 apply Finset.eq_empty_iff_forall_notMem.mpr
 intro s hs
 have hm:edgeLab p (Sum.inl ⟨s,hs⟩)∈(skeleton p).emptyCuspData.internalEdges {root p}:=by
  simp only [MulticurveCutData.internalEdges,Finset.mem_filter,Finset.mem_univ,
   Finset.mem_singleton,CutSkeleton.emptyCuspData,CutSkeleton.cutData,skeleton,
   Equiv.symm_apply_apply,rawVertex,root,and_self]
 rw [he] at hm
 exact Finset.notMem_empty _ hm

/-- EVERY original exterior block has one original labelled slot. -/
theorem candidate_block_card_one (v:Fin (Fintype.card (Vertex p)))
 (hv:v∈leadingCandidates (skeleton p) {root p} (fun _=>h))(b:Block p):b.val.card=1:=by
 have hu:({root p}:Finset _).Nonempty:=Finset.singleton_nonempty _
 have hnot:outer p b∉({root p}:Finset _):=by
  simpa only [Finset.mem_singleton] using outer_ne_root p b
 have hd:(skeleton p).degree (outer p b)=1:=by
  by_cases he:outer p b=v
  · have hCover:∀e:Fin (Fintype.card p.Edge),
     (skeleton p).edgeVertex (e,0)∈({root p}:Finset _) ∨
      (skeleton p).edgeVertex (e,1)∈({root p}:Finset _):=by
       intro e
       obtain ⟨d,hd⟩:=skeleton_star p e
       fin_cases d
       · exact Or.inl (Finset.mem_singleton.mpr hd)
       · exact Or.inr (Finset.mem_singleton.mpr hd)
    have hh:=candidate_root_degree (skeleton p) (skeleton_connected p) {root p} hu
     (fun _=>h) hCover v hv
    simpa only [Finset.card_singleton,←he] using hh
  · exact candidate_other_degree_one (skeleton p) (skeleton_connected p) {root p} hu
      (fun _=>h) v hv (outer p b) hnot he
 rw [exterior_degree] at hd
 exact hd

/-- Complete shape of every contributing original candidate, before all
lengths, densities and tests. -/
theorem candidate_original_shape (v:Fin (Fintype.card (Vertex p)))
 (hv:v∈leadingCandidates (skeleton p) {root p} (fun _=>h)):
 h=0 ∧ p.pairs=∅ ∧ ∀b∈p.blocks,b.card=1:=by
 exact ⟨candidate_carrier_genus_zero p h v hv,candidate_pairs_empty p h v hv,
  fun b hb=>candidate_block_card_one p h v hv ⟨b,hb⟩⟩

end WP.V5.OriginalLeadingPattern
