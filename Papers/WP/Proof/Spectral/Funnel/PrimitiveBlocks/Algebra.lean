import Mathlib

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.PrimitiveBlocks
universe u
abbrev Block := ℤ×ℤ
variable {G:Type u} [Group G]

def blockElement (A B:G) (p:Block) : G := A^p.1*B^p.2
def blockProduct (A B:G) (xs:List Block) : G := (xs.map (blockElement A B)).prod

@[simp] lemma block_product_nil (A B:G) : blockProduct A B []=1 := rfl
@[simp] lemma block_product_cons (A B:G) (p:Block) (xs:List Block) :
    blockProduct A B (p::xs)=blockElement A B p*blockProduct A B xs := rfl
lemma block_product_append (A B:G) (xs ys:List Block) :
    blockProduct A B (xs++ys)=blockProduct A B xs*blockProduct A B ys := by
  simp only [blockProduct,List.map_append,List.prod_append]

/-- Cyclic rotation is actual GROUP conjugacy, not just equal length. -/
lemma block_rotate_conjugate (A B:G) (xs ys:List Block) :
    IsConj (blockProduct A B (xs++ys)) (blockProduct A B (ys++xs)) := by
  apply isConj_iff.mpr
  refine ⟨(blockProduct A B xs)⁻¹,?_⟩
  rw [block_product_append,block_product_append]
  group

def Shortest (A B g:G) (xs:List Block) : Prop :=
  IsConj g (blockProduct A B xs) ∧
    ∀ys:List Block,IsConj g (blockProduct A B ys) → xs.length≤ys.length

/-- A true minimum of a nonempty set of finite-code lengths. The final
actual source will supply the code by its actual A/B group generation. -/
lemma exists_shortest (A B g:G) (h:∃xs:List Block,IsConj g (blockProduct A B xs)) :
    ∃xs:List Block,Shortest A B g xs := by
  classical
  have hn:∃n:ℕ,∃xs:List Block,xs.length=n ∧ IsConj g (blockProduct A B xs) := by
    obtain ⟨xs,hxs⟩ := h
    exact ⟨xs.length,xs,rfl,hxs⟩
  obtain ⟨xs,hxs,hconj⟩ := Nat.find_spec hn
  refine ⟨xs,hconj,?_⟩
  intro ys hys
  rw [hxs]
  exact Nat.find_min' hn ⟨ys,rfl,hys⟩

lemma shortest_rotate (A B g:G) (xs ys:List Block)
    (h:Shortest A B g (xs++ys)) : Shortest A B g (ys++xs) := by
  refine ⟨h.1.trans (block_rotate_conjugate A B xs ys),?_⟩
  intro zs hz
  simpa only [List.length_append,Nat.add_comm] using h.2 zs hz

lemma merge_zero_a (A B:G) (p q:Block) (h:q.1=0) (xs ys:List Block) :
    blockProduct A B (xs++p::q::ys)=
      blockProduct A B (xs++(p.1,p.2+q.2)::ys) := by
  simp only [block_product_append,block_product_cons,blockElement,h,zpow_zero,
    one_mul,zpow_add]
  group

lemma merge_zero_b (A B:G) (p q:Block) (h:p.2=0) (xs ys:List Block) :
    blockProduct A B (xs++p::q::ys)=
      blockProduct A B (xs++(p.1+q.1,q.2)::ys) := by
  simp only [block_product_append,block_product_cons,blockElement,h,zpow_zero,
    mul_one,zpow_add]
  group

end WP.V5.Spectral.PrimitiveBlocks
