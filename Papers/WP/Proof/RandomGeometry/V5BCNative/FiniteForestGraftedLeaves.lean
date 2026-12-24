import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideBaseProposal.Target
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.GlobalNonobtuse

/-! The original finite forest leaf count is the cardinality of its
physical leaf vertices, with each artificial child root removed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot FiniteAnySidePriorProposal CyclicReroot
open WP.V5.Brownian.BC.Geometry

def actualLeafIndexEquiv (t : FiniteTree) :
    LeafIndex t.1 ≃ {v : Vertex (.inl t) // IsLeaf (.inl t) v} := by
  let E := (vertexPartitionEquiv t.1).trans (vertexIndexEquiv t)
  let e (i : LeafIndex t.1) : {v : Vertex (.inl t) // IsLeaf (.inl t) v} :=
    ⟨E (.inr i), actual_vertexAngles_leaf t i⟩
  have hi : Injective e := fun a b hab => Sum.inr.inj (E.injective (congrArg Subtype.val hab))
  have hs : Surjective e := by
    intro v
    obtain ⟨x,hx⟩ := E.surjective v.val
    rcases x with c | i
    · have h := v.property
      rw [← hx] at h
      change vertexAngles (.inl t) (E (.inl c)) = none at h
      rw [show vertexAngles (.inl t) (E (.inl c)) = some (cubicAngles t.1 t.2 c)
        from actual_vertexAngles_cubic t c] at h
      contradiction
    · exact ⟨i, Subtype.ext hx⟩
  exact Equiv.ofBijective e ⟨hi,hs⟩

private def originalRealChildLeafEquiv (t : FiniteTree) :
    LeafNodeIndex t.1 ≃ {v : RealChildVertex (.inl t) // IsLeaf (.inl t) v.val} := by
  let E := actualLeafIndexEquiv t
  have hIndex (i : LeafIndex t.1) : (E i).val = actualLeafVertex t i := rfl
  let e (i : LeafNodeIndex t.1) : {v : RealChildVertex (.inl t) // IsLeaf (.inl t) v.val} :=
    ⟨⟨(E (.inr i)).val, by
      rw [hIndex]
      change vertexAddress t.1 (vertexPartitionEquiv t.1 (.inr (.inr i))) ≠ none
      rw [vertexPartition_leaf]
      exact Option.some_ne_none _⟩,
      (E (.inr i)).property⟩
  have hi : Injective e := by
    intro a b hab
    apply Sum.inr.inj (α := Unit)
    apply E.injective
    exact Subtype.ext (congrArg (fun q : {v : RealChildVertex (.inl t) // IsLeaf (.inl t) v.val} =>
      q.val.val) hab)
  have hs : Surjective e := by
    intro v
    obtain ⟨i,hi⟩ := E.surjective ⟨v.val.val,v.property⟩
    have hV := congrArg Subtype.val hi
    cases i with
    | inl u =>
      cases u
      exact (v.val.property (by
        change v.val.val.val = none
        rw [←hV,hIndex]
        rfl)).elim
    | inr i => exact ⟨i,Subtype.ext (Subtype.ext hV)⟩
  exact Equiv.ofBijective e ⟨hi,hs⟩

private def originalPatchLeafEquiv (d : FiniteForestSeed) :
    RedPiece d.1 ≃ {v : InteriorIndex d.1 // forestLeaf d (.inl v)} := by
  let e (r : RedPiece d.1) : {v : InteriorIndex d.1 // forestLeaf d (.inl v)} :=
    ⟨.inr r, actual_vertexAngles_leaf ⟨d.1.shape,d.2.1.1⟩ (redPieceLeaf d.1 r)⟩
  have hi : Injective e := fun _ _ he => Sum.inr.inj (congrArg Subtype.val he)
  have hs : Surjective e := by
    rintro ⟨v,hv⟩
    cases v with
    | inl c =>
      have h := actual_vertexAngles_cubic ⟨d.1.shape,d.2.1.1⟩ c
      change vertexAngles (.inl ⟨d.1.shape,d.2.1.1⟩)
        (vertexIndexEquiv ⟨d.1.shape,d.2.1.1⟩ (vertexPartitionEquiv d.1.shape (.inl c))) = none at hv
      rw [h] at hv
      contradiction
    | inr r => exact ⟨r,Subtype.ext rfl⟩
  exact Equiv.ofBijective e ⟨hi,hs⟩

/-- Count the original red leaves and the actual non-artificial leaves
on every finite child of the same physical graft. -/
theorem forestLeafCount_eq_card_actual (d : FiniteForestSeed) :
    forestLeafCount d = Nat.card {v : GraftVertex (finiteGraftedData d) // forestLeaf d v} := by
  classical
  let E := Equiv.subtypeSum (p := forestLeaf d)
  let B (j : BlackPort d.1) := {v : RealChildVertex (.inl (d.2.2 j)) // IsLeaf (.inl (d.2.2 j)) v.val}
  let F : {v : Σ j : BlackPort d.1, RealChildVertex (.inl (d.2.2 j)) // forestLeaf d (.inr v)} ≃
      (Σ j : BlackPort d.1, B j) :=
    { toFun := fun v => ⟨v.val.1,⟨v.val.2,v.property⟩⟩
      invFun := fun v => ⟨⟨v.1,v.2.val⟩,v.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : ∀ j, Finite (B j) := fun j => Finite.of_equiv _ (originalRealChildLeafEquiv (d.2.2 j))
  letI : Finite {v : InteriorIndex d.1 // forestLeaf d (.inl v)} :=
    Finite.of_equiv _ (originalPatchLeafEquiv d)
  letI : Finite {v : Σ j : BlackPort d.1, RealChildVertex (.inl (d.2.2 j)) // forestLeaf d (.inr v)} :=
    Finite.of_equiv _ F.symm
  have hSum : (∑ j : BlackPort d.1, (d.2.2 j).1.numLeaves) = Nat.card (Σ j, B j) := by
    rw [Nat.card_sigma]
    apply Finset.sum_congr rfl
    intro j _
    exact (leafNodeIndex_card _).symm.trans (Nat.card_congr (originalRealChildLeafEquiv (d.2.2 j)))
  calc
    forestLeafCount d = Nat.card (RedPiece d.1) + Nat.card (Σ j, B j) := by
      rw [forestLeafCount,redPiece_card,hSum]
    _ = Nat.card {v : InteriorIndex d.1 // forestLeaf d (.inl v)} +
        Nat.card {v : Σ j : BlackPort d.1, RealChildVertex (.inl (d.2.2 j)) // forestLeaf d (.inr v)} :=
      congrArg₂ (·+·) (Nat.card_congr (originalPatchLeafEquiv d)) (Nat.card_congr F.symm)
    _ = _ := Nat.card_sum.symm.trans (Nat.card_congr E.symm)

end WP.V5.Brownian.BC.FiniteForestCoding
