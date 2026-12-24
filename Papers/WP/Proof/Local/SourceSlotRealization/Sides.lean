import Papers.WP.Proof.Local.SourceSlotRealization.Skeleton

/-! Complete labelled carrier-side bijection, including both distinct sides
of every loop. No cardinal-only replacement for the original slots is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.SourceSlotRealization
open Set WP.External WP.Critical WP.V5.Local
variable {k : ℕ} (p : SlotPattern k)

abbrev RawSide := {q : p.Edge×Fin 2 // rawVertex p q=Sum.inl ()}

def rawSideSlot (q : RawSide p) : Fin k :=
  match q.val.1 with
  | Sum.inl s=>(pairLab p s q.val.2).val
  | Sum.inr i=>i.val

lemma external_side_zero (i : {i // i∈p.externalSlots}) (b : Fin 2)
    (hb : rawVertex p (Sum.inr i,b)=Sum.inl ()) : b=0 := by
  by_contra hn
  have he : Sum.inr (blockOf p i)=Sum.inl () := by
    simpa only [rawVertex,hn,ite_false] using hb
  cases he

lemma rawSideSlot_injective : Function.Injective (rawSideSlot p) := by
  rintro ⟨⟨e,b⟩,hb⟩ ⟨⟨f,d⟩,hd⟩ he
  cases e with
  | inl s=>
    cases f with
    | inl t=>
      change (pairLab p s b).val=(pairLab p t d).val at he
      have hst : s=t := pairs_eq_of_common p s t (pairLab_mem p s b) (he.symm ▸ pairLab_mem p t d)
      subst t
      have hbd := pairLab_injective p s he
      subst d
      rfl
    | inr i=>
      change (pairLab p s b).val=i.val at he
      exact False.elim ((paired_not_external p s (pairLab_mem p s b)) (he.symm ▸ i.property))
  | inr i=>
    cases f with
    | inl s=>
      change i.val=(pairLab p s d).val at he
      exact False.elim ((paired_not_external p s (pairLab_mem p s d)) (he ▸ i.property))
    | inr j=>
      change i.val=j.val at he
      have hij : i=j := Subtype.ext he
      subst j
      have hb0 := external_side_zero p i b hb
      have hd0 := external_side_zero p i d hd
      subst b
      subst d
      rfl

lemma rawSideSlot_surjective : Function.Surjective (rawSideSlot p) := by
  intro i
  by_cases hp : ∃s∈p.pairs,i∈s
  · obtain ⟨s,hs,hi⟩ := hp
    obtain ⟨b,hb⟩ := pairLab_surjective p ⟨s,hs⟩ hi
    exact ⟨⟨(Sum.inl ⟨s,hs⟩,b),rfl⟩,hb⟩
  · have hi : i∈p.externalSlots := by
      simp only [SlotPattern.externalSlots,Finset.mem_sdiff,Finset.mem_univ,true_and]
      intro hx
      obtain ⟨s,hs,his⟩ := Finset.mem_biUnion.mp hx
      exact hp ⟨s,hs,his⟩
    exact ⟨⟨(Sum.inr ⟨i,hi⟩,0),rawVertex_zero p _⟩,rfl⟩

def rawSlotEquiv : RawSide p≃Fin k :=
  Equiv.ofBijective (rawSideSlot p) ⟨rawSideSlot_injective p,rawSideSlot_surjective p⟩

def rawLab : Fin k≃RawSide p := (rawSlotEquiv p).symm

def sideIndexEquiv : RawSide p≃CutSlot.CarrierSide (skeleton p).emptyCuspData (root p) where
  toFun q:=⟨(edgeLab p q.val.1,q.val.2),by
    change vertexLab p (rawVertex p ((edgeLab p).symm (edgeLab p q.val.1),q.val.2))=root p
    rw [Equiv.symm_apply_apply]
    exact congrArg (vertexLab p) q.property⟩
  invFun q:=⟨((edgeLab p).symm q.val.1,q.val.2),by
    exact (vertexLab p).injective q.property⟩
  left_inv q:=by
    apply Subtype.ext
    exact Prod.ext ((edgeLab p).symm_apply_apply q.val.1) rfl
  right_inv q:=by
    apply Subtype.ext
    exact Prod.ext ((edgeLab p).apply_symm_apply q.val.1) rfl

/-- EXACT original slot labels, not a numeric equal-cardinality witness. -/
def lab : Fin k≃CutSlot.CarrierSide (skeleton p).emptyCuspData (root p) :=
  (rawLab p).trans (sideIndexEquiv p)

lemma rawLab_pair (s : Pair p) (b : Fin 2) :
    rawLab p (pairLab p s b).val=⟨(Sum.inl s,b),rfl⟩ := by
  apply (rawSlotEquiv p).injective
  exact (rawSlotEquiv p).apply_symm_apply _

lemma rawLab_external (i : {i // i∈p.externalSlots}) :
    rawLab p i.val=⟨(Sum.inr i,0),rawVertex_zero p _⟩ := by
  apply (rawSlotEquiv p).injective
  exact (rawSlotEquiv p).apply_symm_apply _

lemma lab_pair (s : Pair p) (b : Fin 2) :
    (lab p (pairLab p s b).val).val=(edgeLab p (Sum.inl s),b) := by
  simp only [lab,Equiv.trans_apply,rawLab_pair,sideIndexEquiv]
  rfl

lemma lab_external (i : {i // i∈p.externalSlots}) :
    (lab p i.val).val=(edgeLab p (Sum.inr i),0) := by
  simp only [lab,Equiv.trans_apply,rawLab_external,sideIndexEquiv]
  rfl

/-- The same complete slot labels for arbitrary component genera and all
original cusp labels. Those data do not change actual half-edge incidence. -/
def labData {n : ℕ} (a : Fin (Fintype.card (Vertex p))→ℕ)
    (sigma : Fin n→Fin (Fintype.card (Vertex p))) :
    Fin k≃CutSlot.CarrierSide ((skeleton p).cutData a sigma) (root p) := lab p

lemma labData_pair {n : ℕ} (a : Fin (Fintype.card (Vertex p))→ℕ)
    (sigma : Fin n→Fin (Fintype.card (Vertex p))) (s : Pair p) (b : Fin 2) :
    (labData p a sigma (pairLab p s b).val).val=(edgeLab p (Sum.inl s),b) := lab_pair p s b

lemma labData_external {n : ℕ} (a : Fin (Fintype.card (Vertex p))→ℕ)
    (sigma : Fin n→Fin (Fintype.card (Vertex p))) (i : {i // i∈p.externalSlots}) :
    (labData p a sigma i.val).val=(edgeLab p (Sum.inr i),0) := lab_external p i

end WP.V5.SourceSlotRealization
