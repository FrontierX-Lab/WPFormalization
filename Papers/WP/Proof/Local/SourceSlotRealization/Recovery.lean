import Papers.WP.Proof.Local.SourceSlotRealization.Sides

/-! The original pair matching and exterior partition are recovered EXACTLY
from the constructed graph and original slot labels, for any genus/cusp data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.SourceSlotRealization
open Set WP.External WP.Critical WP.V5.Local
variable {k n : ℕ} (p : SlotPattern k)
  (a : Fin (Fintype.card (Vertex p))→ℕ) (sigma : Fin n→Fin (Fintype.card (Vertex p)))
local notation "D" => CutSkeleton.cutData (skeleton p) a sigma
local notation "L" => labData p a sigma

lemma pair_opposite (s : Pair p) (b : Fin 2) :
    CutSlot.oppositeVertex D (root p) L (pairLab p s b).val=root p := by
  unfold CutSlot.oppositeVertex
  rw [labData_pair]
  change (skeleton p).edgeVertex (edgeLab p (Sum.inl s),b.rev)=root p
  simp only [skeleton,Equiv.symm_apply_apply,rawVertex,root]

lemma external_opposite (i : {i // i∈p.externalSlots}) :
    CutSlot.oppositeVertex D (root p) L i.val=outer p (blockOf p i) := by
  unfold CutSlot.oppositeVertex
  rw [labData_external]
  change (skeleton p).edgeVertex (edgeLab p (Sum.inr i),1)=outer p (blockOf p i)
  exact (skeleton_external p i).2

lemma pairFiber_original (s : Pair p) :
    CutSlot.pairFiber D (root p) L (edgeLab p (Sum.inl s))=s.val := by
  ext i
  constructor
  · intro hi
    have he:= (CutSlot.mem_pairFiber D (root p) L _ i).mp hi
    change (L i).val.1=edgeLab p (Sum.inl s) at he
    let b:=(L i).val.2
    have hh : (L i).val=(L (pairLab p s b).val).val := by
      rw [labData_pair]
      exact Prod.ext he rfl
    have hi':=(L).injective (Subtype.ext hh)
    rw [hi']
    exact pairLab_mem p s b
  · intro hi
    obtain ⟨b,hb⟩ := pairLab_surjective p s hi
    rw [←hb]
    apply (CutSlot.mem_pairFiber D (root p) L _ _).mpr
    exact congrArg Prod.fst (labData_pair p a sigma s b)

lemma outerFiber_original (b : Block p) : CutSlot.outerFiber D (root p) L (outer p b)=b.val := by
  ext i
  constructor
  · intro hi
    have he:= (CutSlot.mem_outerFiber D (root p) L _ i).mp hi
    by_cases hp : ∃s∈p.pairs,i∈s
    · obtain ⟨s,hs,his⟩:=hp
      obtain ⟨d,hd⟩:=pairLab_surjective p ⟨s,hs⟩ his
      rw [←hd,pair_opposite] at he
      exact False.elim (outer_ne_root p b he.symm)
    · have hiE : i∈p.externalSlots := by
        simp only [SlotPattern.externalSlots,Finset.mem_sdiff,Finset.mem_univ,true_and]
        intro hx
        obtain ⟨s,hs,his⟩:=Finset.mem_biUnion.mp hx
        exact hp ⟨s,hs,his⟩
      let iE : {i // i∈p.externalSlots}:=⟨i,hiE⟩
      rw [external_opposite p a sigma iE] at he
      have hb : blockOf p iE=b := Sum.inr.inj ((vertexLab p).injective he)
      exact hb ▸ blockOf_mem p iE
  · intro hi
    let iE : {i // i∈p.externalSlots}:=⟨i,block_mem_external p b hi⟩
    apply (CutSlot.mem_outerFiber D (root p) L _ _).mpr
    have hb : blockOf p iE=b:=blockOf_eq_of_mem p iE b hi
    exact (external_opposite p a sigma iE).trans (congrArg (outer p) hb)

lemma pairs_original : CutSlot.pairs D (root p) L=p.pairs := by
  ext s
  constructor
  · intro hs
    obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hs
    obtain ⟨q,rfl⟩:=(edgeLab p).surjective e
    cases q with
    | inl t=>
      rw [pairFiber_original]
      exact t.property
    | inr i=>
      have hh:=(CutSlot.mem_selfEdges D (root p) _).mp he 1
      have ht:=(skeleton_external p i).2
      exact False.elim (outer_ne_root p (blockOf p i) (ht.symm.trans hh))
  · intro hs
    refine Finset.mem_image.mpr ⟨edgeLab p (Sum.inl ⟨s,hs⟩),?_,pairFiber_original p a sigma ⟨s,hs⟩⟩
    apply (CutSlot.mem_selfEdges D (root p) _).mpr
    intro b
    change (skeleton p).edgeVertex (edgeLab p (Sum.inl ⟨s,hs⟩),b)=root p
    simp only [skeleton,Equiv.symm_apply_apply,rawVertex,root]

lemma blocks_original : CutSlot.blocks D (root p) L=p.blocks := by
  ext b
  constructor
  · intro hb
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hb
    obtain ⟨q,rfl⟩:=(vertexLab p).surjective v
    cases q with
    | inl u=>
      cases u
      exact False.elim (((CutSlot.mem_outsideVertices D (root p) L _).mp hv).1 rfl)
    | inr t=>
      rw [show vertexLab p (Sum.inr t)=outer p t from rfl,outerFiber_original]
      exact t.property
  · intro hb
    refine Finset.mem_image.mpr ⟨outer p ⟨b,hb⟩,?_,outerFiber_original p a sigma ⟨b,hb⟩⟩
    apply (CutSlot.mem_outsideVertices D (root p) L _).mpr
    exact ⟨outer_ne_root p _,by rw [outerFiber_original];exact p.block_nonempty b hb⟩

/-- The original exterior condition is also produced from its nonempty
exterior partition, rather than supplied as an extra graph hypothesis. -/
theorem source_exterior : ∃i:Fin k,CutSlot.oppositeVertex D (root p) L i≠root p := by
  obtain ⟨b,hb⟩:=p.hasExterior
  obtain ⟨i,hi⟩:=p.block_nonempty b hb
  let iE:{i // i∈p.externalSlots}:=⟨i,block_mem_external p ⟨b,hb⟩ hi⟩
  exact ⟨i,by rw [external_opposite p a sigma iE];exact outer_ne_root p _⟩

lemma slotPattern_ext (q t : SlotPattern k) (hp : q.pairs=t.pairs) (hb : q.blocks=t.blocks) : q=t := by
  cases q
  cases t
  cases hp
  cases hb
  rfl

/-- Exact source record recovery, including original slot labels. -/
theorem source_pattern_recovered :
    CutSlot.toSlotPattern D (root p) L (source_exterior p a sigma)=p := by
  apply slotPattern_ext
  · exact pairs_original p a sigma
  · exact blocks_original p a sigma

end WP.V5.SourceSlotRealization
