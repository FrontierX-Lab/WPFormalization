import Papers.WP.Proof.Local.SlotPatternQuotient.Finite

/-! Actual symmetric-group action on ALL source pairs and exterior blocks. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical BigOperators
namespace WP.V5.SlotQuotient
open WP.V5.Local
variable {k : ℕ}

def relabel (sigma : Equiv.Perm (Fin k)) (p : SlotPattern k) : SlotPattern k where
  pairs:=p.pairs.image (mapSlots sigma)
  blocks:=p.blocks.image (mapSlots sigma)
  pair_card:=by
    intro s hs
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hs
    exact (card_mapSlots sigma t).trans (p.pair_card t ht)
  hasExterior:=p.hasExterior.image _
  block_nonempty:=by
    intro s hs
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hs
    obtain ⟨i,hi⟩:=p.block_nonempty t ht
    exact ⟨sigma i,(mem_mapSlots sigma t _).mpr (by simpa using hi)⟩
  pairs_disjoint:=by
    intro s hs t ht hne
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hs
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp ht
    exact mapSlots_disjoint sigma (p.pairs_disjoint hu hv (fun h=>hne (congrArg (mapSlots sigma) h)))
  blocks_disjoint:=by
    intro s hs t ht hne
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hs
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp ht
    exact mapSlots_disjoint sigma (p.blocks_disjoint hu hv (fun h=>hne (congrArg (mapSlots sigma) h)))
  pair_block_disjoint:=by
    intro s hs t ht
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hs
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp ht
    exact mapSlots_disjoint sigma (p.pair_block_disjoint u hu v hv)
  covers:=by
    apply Finset.eq_univ_of_forall
    intro i
    have hi : sigma.symm i∈p.pairs.biUnion id ∪p.blocks.biUnion id := by rw [p.covers];exact Finset.mem_univ _
    rcases Finset.mem_union.mp hi with hi|hi
    · apply Finset.mem_union.mpr
      left
      obtain ⟨s,hs,his⟩:=Finset.mem_biUnion.mp hi
      exact Finset.mem_biUnion.mpr ⟨mapSlots sigma s,Finset.mem_image.mpr ⟨s,hs,rfl⟩,(mem_mapSlots _ _ _).mpr his⟩
    · apply Finset.mem_union.mpr
      right
      obtain ⟨s,hs,his⟩:=Finset.mem_biUnion.mp hi
      exact Finset.mem_biUnion.mpr ⟨mapSlots sigma s,Finset.mem_image.mpr ⟨s,hs,rfl⟩,(mem_mapSlots _ _ _).mpr his⟩

@[simp] theorem relabel_pairs (sigma : Equiv.Perm (Fin k)) (p : SlotPattern k) :
    (relabel sigma p).pairs=p.pairs.image (mapSlots sigma) := rfl
@[simp] theorem relabel_blocks (sigma : Equiv.Perm (Fin k)) (p : SlotPattern k) :
    (relabel sigma p).blocks=p.blocks.image (mapSlots sigma) := rfl

@[simp] theorem relabel_one (p : SlotPattern k) : relabel 1 p=p := by
  apply pattern_ext
  · change p.pairs.image (mapSlots 1)=p.pairs
    simpa only [Finset.image_id] using Finset.image_congr (s:=p.pairs) (g:=id) (fun s _=>mapSlots_one s)
  · change p.blocks.image (mapSlots 1)=p.blocks
    simpa only [Finset.image_id] using Finset.image_congr (s:=p.blocks) (g:=id) (fun s _=>mapSlots_one s)

@[simp] theorem relabel_mul (sigma tau : Equiv.Perm (Fin k)) (p : SlotPattern k) :
    relabel (sigma*tau) p=relabel sigma (relabel tau p) := by
  apply pattern_ext <;> simp only [relabel_pairs,relabel_blocks,Finset.image_image]
  · exact Finset.image_congr (fun s _=>mapSlots_mul sigma tau s)
  · exact Finset.image_congr (fun s _=>mapSlots_mul sigma tau s)

instance patternAction : MulAction (Equiv.Perm (Fin k)) (SlotPattern k) where
  smul:=relabel
  one_smul:=relabel_one
  mul_smul:=relabel_mul

@[simp] theorem smul_eq_relabel (sigma : Equiv.Perm (Fin k)) (p : SlotPattern k) :
    sigma • p=relabel sigma p := rfl

@[simp] theorem relabel_selfPairs (sigma : Equiv.Perm (Fin k)) (p : SlotPattern k) :
    (relabel sigma p).selfPairs=p.selfPairs := by
  exact Finset.card_image_of_injective _ (mapSlots_injective sigma)

@[simp] theorem relabel_exteriorCount (sigma : Equiv.Perm (Fin k)) (p : SlotPattern k) :
    (relabel sigma p).exteriorCount=p.exteriorCount := by
  exact Finset.card_image_of_injective _ (mapSlots_injective sigma)
end WP.V5.SlotQuotient
