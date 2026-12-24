import Papers.WP.Proof.Local.SourcePositiveOrthant.FullPatterns
import Mathlib.Algebra.Order.Antidiag.Finsupp

/-! The coefficient index is constructed from the ORIGINAL Block p,
with every signed Euler genus assignment retained. Safe finite bounds
are proved from Euler, rather than imposed as a new source restriction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical BigOperators
namespace WP.V5.ExteriorSeries
open WP.V5.Local WP.V5.SourceSlotRealization WP.V5.ExteriorSource
variable {k:ℕ}(p:SlotPattern k)

abbrev BlockIndex:=Fin (Fintype.card (Block p))
def blockIndex:BlockIndex p≃Block p:=(Fintype.equivFin _).symm

theorem card_blocks : Fintype.card (Block p)=p.exteriorCount:=by
 simp only [Block,SlotPattern.exteriorCount,Fintype.card_coe]

def degree (i:BlockIndex p):ℕ:=((blockIndex p) i).val.card

def genusFamily (g h0:ℕ):Finset (BlockIndex p→ℕ):=
 (Fintype.piFinset (fun _=>Finset.range (g+p.selfPairs+Fintype.card (Block p)+1))).filter
   (fun gen=>(∑i,(gen i:ℤ))+(h0:ℤ)+(k:ℤ)-(p.selfPairs:ℤ)=(g:ℤ)+Fintype.card (Block p))

theorem mem_genusFamily_iff (g h0:ℕ)(gen:BlockIndex p→ℕ):
 gen∈genusFamily p g h0 ↔
 (∑i,(gen i:ℤ))+(h0:ℤ)+(k:ℤ)-(p.selfPairs:ℤ)=(g:ℤ)+Fintype.card (Block p):=by
 constructor
 · intro h;exact (Finset.mem_filter.mp h).2
 · intro he
   apply Finset.mem_filter.mpr
   refine ⟨Fintype.mem_piFinset.mpr ?_,he⟩
   intro i
   apply Finset.mem_range.mpr
   have hi:gen i≤∑j,gen j:=Finset.single_le_sum (fun j _=>Nat.zero_le (gen j)) (Finset.mem_univ i)
   have hcast:(∑j,(gen j:ℤ))=((∑j,gen j:ℕ):ℤ):=by simp only [Nat.cast_sum]
   rw [hcast] at he
   omega

/-- The actual outside degrees sum to k-2sigma, with NO extra halfside
or self-pair. This is derived from the original disjoint covering. -/
theorem degree_sum : (∑i:BlockIndex p,(degree p i:ℤ))=(k:ℤ)-2*(p.selfPairs:ℤ):=by
 have hP:(p.pairs.biUnion id).card=2*p.selfPairs:=by
   change (p.pairs.biUnion (fun s=>s)).card=2*p.selfPairs
   rw [Finset.card_biUnion p.pairs_disjoint]
   calc
    _=∑s∈p.pairs,2:=Finset.sum_congr rfl (fun s hs=>p.pair_card s hs)
    _=2*p.selfPairs:=by simp [SlotPattern.selfPairs,Nat.mul_comm]
 have hB:(p.blocks.biUnion id).card=∑b∈p.blocks,b.card:=by
   change (p.blocks.biUnion (fun b=>b)).card=∑b∈p.blocks,b.card
   exact Finset.card_biUnion p.blocks_disjoint
 have hdis:Disjoint (p.pairs.biUnion id) (p.blocks.biUnion id):=by
   apply Finset.disjoint_left.mpr
   intro i hi hj
   obtain ⟨s,hs,his⟩:=Finset.mem_biUnion.mp hi
   obtain ⟨b,hb,hib⟩:=Finset.mem_biUnion.mp hj
   exact Finset.disjoint_left.mp (p.pair_block_disjoint s hs b hb) his hib
 have hCov:=congrArg Finset.card p.covers
 rw [Finset.card_union_of_disjoint hdis,hP,hB,Finset.card_univ,Fintype.card_fin] at hCov
 have hDeg:(∑i:BlockIndex p,degree p i)=∑b∈p.blocks,b.card:=by
   calc
    _=∑b:Block p,b.val.card:=(blockIndex p).sum_comp (fun b=>b.val.card)
    _= _ :=Finset.sum_coe_sort p.blocks (fun b=>b.card)
 have hNat:2*p.selfPairs+(∑i:BlockIndex p,degree p i)=k:=by rwa [hDeg]
 have hInt:2*(p.selfPairs:ℤ)+(∑i:BlockIndex p,(degree p i:ℤ))=(k:ℤ):=by exact_mod_cast hNat
 omega

end WP.V5.ExteriorSeries
