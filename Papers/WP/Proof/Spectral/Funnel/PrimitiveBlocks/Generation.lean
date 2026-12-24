import Papers.WP.Proof.Spectral.Funnel.PrimitiveBlocks.Algebra

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.PrimitiveBlocks
universe u v
variable {G:Type u} {H:Type v} [Group G] [Group H]

def inverseBlocks (xs:List Block) : List Block :=
  xs.reverse.flatMap (fun p=>[(0,-p.2),(-p.1,0)])

lemma inverse_blocks_product (A B:G) (xs:List Block) :
    blockProduct A B (inverseBlocks xs)=(blockProduct A B xs)⁻¹ := by
  induction xs with
  | nil => simp only [inverseBlocks,List.reverse_nil,List.flatMap_nil,block_product_nil,inv_one]
  | cons p xs ih =>
    simp only [inverseBlocks,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,block_product_append,block_product_cons,block_product_nil,
      blockElement,zpow_zero,one_mul,mul_one,zpow_neg,mul_inv_rev]
    change blockProduct A B (inverseBlocks xs)*((B^p.2)⁻¹*(A^p.1)⁻¹)=_
    rw [ih]

/-- The genuine subgroup of finite A/B block products, constructed with its
inverse/multiplication proofs; no presentation or existence field is assumed. -/
def codedSubgroup (A B:G) : Subgroup G where
  carrier := {g | ∃xs:List Block,blockProduct A B xs=g}
  one_mem' := ⟨[],rfl⟩
  mul_mem' := by
    rintro x y ⟨xs,rfl⟩ ⟨ys,rfl⟩
    exact ⟨xs++ys,block_product_append A B xs ys⟩
  inv_mem' := by
    rintro x ⟨xs,rfl⟩
    exact ⟨inverseBlocks xs,inverse_blocks_product A B xs⟩

/-- Actual generation supplies a finite code, prior to cyclic minimization. -/
theorem code_exists_of_mem_closure (A B g:G)
    (hg:g∈Subgroup.closure {A,B}) :
    ∃xs:List Block,blockProduct A B xs=g := by
  apply (show Subgroup.closure {A,B}≤codedSubgroup A B from ?_) hg
  apply (Subgroup.closure_le (codedSubgroup A B)).2
  intro x hx
  rcases hx with rfl|rfl
  · exact ⟨[(1,0)],by simp only [block_product_cons,block_product_nil,blockElement,
      zpow_one,zpow_zero,mul_one]⟩
  · exact ⟨[(0,1)],by simp only [block_product_cons,block_product_nil,blockElement,
      zpow_one,zpow_zero,one_mul,mul_one]⟩

lemma map_block_product (f:G→*H) (A B:G) (xs:List Block) :
    f (blockProduct A B xs)=blockProduct (f A) (f B) xs := by
  induction xs with
  | nil => simp only [block_product_nil,map_one]
  | cons p xs ih =>
    simp only [block_product_cons,blockElement,map_mul,map_zpow,ih]

end WP.V5.Spectral.PrimitiveBlocks
