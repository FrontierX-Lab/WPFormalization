import Papers.WP.Proof.Local.ExteriorAllocation.Slots

/-! Original root plus EACH original exterior block, without block
quotients or extra factorials. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped Classical BigOperators
namespace WP.V5.ExteriorSource
open WP.V5.Local WP.V5.SourceSlotRealization
variable {k:ℕ}(p:SlotPattern k)

/-- Every vertex function is exactly its root value and original-block
function. No exterior relabelling or sorting is performed. -/
def rootBlockEquiv {V:Type*} :
 (Fin (Fintype.card (Vertex p))→V)≃V×(Block p→V) where
 toFun f:=⟨f (root p),fun b=>f (outer p b)⟩
 invFun a v:=match (vertexLab p).symm v with
  | Sum.inl _=>a.1
  | Sum.inr b=>a.2 b
 left_inv f:=by
  funext v
  obtain ⟨w,rfl⟩:=(vertexLab p).surjective v
  cases w with
  | inl u=>cases u;simp only [Equiv.symm_apply_apply];rfl
  | inr b=>simp only [Equiv.symm_apply_apply];rfl
 right_inv a:=by
  apply Prod.ext
  · simp only [root,Equiv.symm_apply_apply]
  · funext b
    simp only [outer,Equiv.symm_apply_apply]

/-- Exact root plus ALL exterior genera/cusps in the source sums. -/
theorem sum_root_blocks {V:Type*}[AddCommMonoid V]
 (f:Fin (Fintype.card (Vertex p))→V) :
 (∑v:Fin (Fintype.card (Vertex p)),f v)=f (root p)+∑b:Block p,f (outer p b) := by
 rw [←Equiv.sum_comp (vertexLab p) f,Fintype.sum_sum_type]
 simp only [Fintype.sum_unique]
 rfl

/-- Actual outside vertices correspond to original nonempty blocks. -/
def outsideBlockVertices : Block p≃
 {v:Fin (Fintype.card (Vertex p)) //v∈(Finset.univ:Finset _).erase (root p)} :=
 Equiv.ofBijective (fun b=>⟨outer p b,by
   simp only [Finset.mem_erase,Finset.mem_univ,and_true]
   exact outer_ne_root p b⟩) ⟨by
    intro a b h
    exact Sum.inr.inj ((vertexLab p).injective (congrArg Subtype.val h)),by
    intro v
    obtain ⟨w,hw⟩:=(vertexLab p).surjective v.val
    cases w with
    | inl u=>
      cases u
      have hne: v.val≠root p:=(Finset.mem_erase.mp v.property).1
      exact False.elim (hne hw.symm)
    | inr b=>exact ⟨b,Subtype.ext hw⟩⟩

/-- Exactly one WP factor for every original exterior block, with no b!. -/
theorem prod_outside_blocks {V:Type*}[CommMonoid V]
 (f:Fin (Fintype.card (Vertex p))→V) :
 (∏v∈Finset.univ.erase (root p),f v)=∏b:Block p,f (outer p b) := by
 have h:=Equiv.prod_comp (outsideBlockVertices p) (fun v=>f v.val)
 rw [Finset.prod_coe_sort] at h
 exact h.symm

end WP.V5.ExteriorSource
