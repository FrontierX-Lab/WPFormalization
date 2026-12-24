import Papers.WP.Proof.Local.GenuineCutModuli.CutGluingUniqueness
import Papers.WP.Proof.Critical.CutGraphData

/-! The connected components of the subgraph of forgotten edges. -/

noncomputable section
set_option autoImplicit false
open Function Finset

namespace WP.External.MulticurveCutData

variable {n r q : ℕ} {D : MulticurveCutData n r} {ι : Fin q ↪ Fin r}

/-- A numbering of the components obtained by gluing the forgotten edges. -/
structure DeletedPartition (D : MulticurveCutData n r) (ι : Fin q ↪ Fin r) where
  size : ℕ
  parent : Fin D.components → Fin size
  onto : Surjective parent
  same : ∀ a b, parent a = parent b ↔ Relation.ReflTransGen (D.DeletedAdjacent ι) a b

namespace DeletedPartition

variable (p : DeletedPartition D ι)

private theorem related_symm {a b : Fin D.components}
    (h : Relation.ReflTransGen (D.DeletedAdjacent ι) a b) :
    Relation.ReflTransGen (D.DeletedAdjacent ι) b a := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e, he, hs | hs⟩ := step
    · exact (Relation.ReflTransGen.single
        (show D.DeletedAdjacent ι _ _ from ⟨e,he,Or.inr hs.symm⟩)).trans ih
    · exact (Relation.ReflTransGen.single
        (show D.DeletedAdjacent ι _ _ from ⟨e,he,Or.inl hs.symm⟩)).trans ih

theorem exists_partition (D : MulticurveCutData n r) (ι : Fin q ↪ Fin r) :
    Nonempty (DeletedPartition D ι) := by
  let s : Setoid (Fin D.components) :=
    ⟨Relation.ReflTransGen (D.DeletedAdjacent ι),
      ⟨fun _ => .refl, fun h => related_symm h, fun h k => h.trans k⟩⟩
  obtain ⟨m,⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient s)
  refine ⟨⟨m,e ∘ Quotient.mk s,e.surjective.comp Quotient.mk_surjective,?_⟩⟩
  intro a b
  exact e.injective.eq_iff.trans Quotient.eq

def block (c : Fin p.size) : Finset (Fin D.components) :=
  univ.filter (fun a => p.parent a = c)

open Classical in
def internal (U : Finset (Fin D.components)) : Finset (Fin r) :=
  univ.filter (fun i => i ∉ Set.range ι ∧
    D.edgeVertex (i,0) ∈ U ∧ D.edgeVertex (i,1) ∈ U)

open Classical in
def removed (c : Fin p.size) : Finset (Fin r) :=
  univ.filter (fun i => i ∉ Set.range ι ∧ p.parent (D.edgeVertex (i,0)) = c)

@[simp] theorem mem_block {v : Fin D.components} {c : Fin p.size} :
    v ∈ p.block c ↔ p.parent v = c := by simp [block]

theorem block_nonempty (c : Fin p.size) : (p.block c).Nonempty := by
  obtain ⟨v,hv⟩ := p.onto c
  exact ⟨v, (p.mem_block).mpr hv⟩

theorem deleted_eq (i : Fin r) (hi : i ∉ Set.range ι) :
    p.parent (D.edgeVertex (i,0)) = p.parent (D.edgeVertex (i,1)) :=
  (p.same _ _).mpr (.single ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩)

theorem internal_block (c : Fin p.size) :
    internal (ι := ι) (D := D) (p.block c) = p.removed c := by
  classical
  ext i
  simp only [internal, removed, mem_filter, mem_univ, true_and, mem_block]
  exact and_congr_right fun hi => by rw [p.deleted_eq i hi, and_self]

end DeletedPartition

end WP.External.MulticurveCutData
