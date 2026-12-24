import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedGlobalPatchComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualSelectedStableOpenRepresentation

/-! Stable choices of four of the original markings on rational fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineRigidity

namespace WP.AlgebraicGeometry.MarkedCurves.RationalTree

variable {K : Type} [Field K] {X : Scheme.{0}} {n : ℕ}
    {q : X ⟶ Spec (CommRingCat.of K)} {s : Fin n → (Spec (CommRingCat.of K) ⟶ X)}

private theorem meet [Finite (IrreducibleComponent X)] [ConnectedSpace ↥X]
    [Nontrivial (IrreducibleComponent X)] (Z : IrreducibleComponent X) :
    ∃ x ∈ Z.val, x ∈ otherComponentSet Z.val := by
  classical
  let V := ⋃ W : {W : IrreducibleComponent X // W ≠ Z}, W.val.val
  have hc : IsClosed V :=
    isClosed_iUnion_of_finite (fun W => isClosed_of_mem_irreducibleComponents _ W.val.property)
  have hcov : Set.univ ⊆ Z.val ∪ V := by
    intro x _
    have hx : x ∈ ⋃₀ irreducibleComponents ↥X := by rw [sUnion_irreducibleComponents]; trivial
    obtain ⟨W, hW, hw⟩ := hx
    by_cases e : (⟨W, hW⟩ : IrreducibleComponent X) = Z
    · exact Or.inl ((show W = Z.val from congrArg Subtype.val e) ▸ hw)
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨⟨W, hW⟩, e⟩, hw⟩)
  obtain ⟨W, hW⟩ := exists_ne Z
  obtain ⟨x, hx⟩ := Z.property.1.1
  obtain ⟨y, hy⟩ := W.property.1.1
  obtain ⟨z, _, hz, hv⟩ := isPreconnected_closed_iff.mp isPreconnected_univ Z.val V
    (isClosed_of_mem_irreducibleComponents _ Z.property) hc hcov ⟨x, trivial, hx⟩
    ⟨y, trivial, Set.mem_iUnion.mpr ⟨⟨W, hW⟩, hy⟩⟩
  obtain ⟨U, hu⟩ := Set.mem_iUnion.mp hv
  exact ⟨z, hz, U.val.val, U.val.property, fun e => U.property (Subtype.ext e), hu⟩

private theorem retain_one {Z : Set X} {j : projectiveLine K ⟶ X}
    {x : projectiveLine K} (hx : x ∈ componentSpecialSet s Z j) :
    ∃ l : Finset (Fin n), l.card ≤ 1 ∧
      ∀ {m : ℕ} (i : Fin m ↪ Fin n), (↑l : Set (Fin n)) ⊆ Set.range i →
        x ∈ componentSpecialSet (s ∘ i) Z j := by
  rcases hx with ⟨k, u, hu⟩ | h
  · refine ⟨{k}, by simp, ?_⟩
    intro m i hi
    obtain ⟨a, ha⟩ := hi (show k ∈ ({k} : Finset (Fin n)) by simp)
    exact Or.inl ⟨a, u, (congrArg (fun v => s v u) ha).trans hu⟩
  exact ⟨∅, by simp, fun _ _ => Or.inr h⟩

private theorem retain_two {Z : Set X} {j : projectiveLine K ⟶ X}
    (h : 3 ≤ (componentSpecialSet s Z j).encard)
    (x : projectiveLine K) (hx : x ∈ componentSpecialSet s Z j) :
    ∃ l : Finset (Fin n), l.card ≤ 2 ∧
      ∀ {m : ℕ} (i : Fin m ↪ Fin n), (↑l : Set (Fin n)) ⊆ Set.range i →
        x ∈ componentSpecialSet (s ∘ i) Z j → 3 ≤ (componentSpecialSet (s ∘ i) Z j).encard := by
  have hn : 1 < (componentSpecialSet s Z j \ {x}).encard := by
    by_contra! ha
    have he := Set.encard_sdiff_singleton_add_one hx
    have hr : (componentSpecialSet s Z j).encard ≤ 1 + 1 := he ▸ add_le_add_left ha 1
    exact (show ¬(3 : ENat) ≤ 1 + 1 by decide) (h.trans hr)
  obtain ⟨y, hy, z, hz, hyz⟩ := Set.one_lt_encard_iff_nontrivial.mp hn
  obtain ⟨a, ha, hu⟩ := retain_one hy.1
  obtain ⟨b, hb, hv⟩ := retain_one hz.1
  refine ⟨a ∪ b, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  intro m i hi hx'
  have hy' := hu i (Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_union_left)) hi)
  have hz' := hv i (Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_union_right)) hi)
  have ht : ({y, z} : Set (projectiveLine K)) ⊆ componentSpecialSet (s ∘ i) Z j \ {x} := by
    rintro _ (rfl | h)
    · exact ⟨hy', hy.2⟩
    rcases h with ⟨⟩
    exact ⟨hz', hz.2⟩
  have h₂ := Set.encard_mono ht
  rw [Set.encard_pair hyz] at h₂
  rw [← Set.encard_sdiff_singleton_add_one hx']
  exact add_le_add_left h₂ 1

/-- Retain at most two labels on a component that meets another component, or
three on a curve with just one component. -/
theorem choose_component [Finite (IrreducibleComponent X)] [ConnectedSpace ↥X]
    (h : RationalComponentStable q s) (Z : IrreducibleComponent X) :
    ∃ l : Finset (Fin n), l.card ≤ (if Nat.card (IrreducibleComponent X) ≤ 1 then 3 else 2) ∧
      ∀ {m : ℕ} (i : Fin m ↪ Fin n), (↑l : Set (Fin n)) ⊆ Set.range i →
        ∃ j : projectiveLine K ⟶ X, IsClosedImmersion j ∧
          j ≫ q = lineStructureMorphism K ∧ Set.range j = Z.val ∧
          3 ≤ (componentSpecialSet (s ∘ i) Z.val j).encard := by
  classical
  obtain ⟨j, hj, hg, hr, ht⟩ := h Z.val Z.property
  split_ifs with hc
  · obtain ⟨x, hx⟩ := Set.encard_pos.mp (lt_of_lt_of_le (by decide) ht)
    obtain ⟨a, ha, hu⟩ := retain_one hx
    obtain ⟨b, hb, hv⟩ := retain_two ht x hx
    refine ⟨a ∪ b, (Finset.card_union_le _ _).trans (by omega), ?_⟩
    intro m i hi
    have hx' := hu i (Set.Subset.trans (Finset.coe_subset.mpr Finset.subset_union_left) hi)
    exact ⟨j, hj, hg, hr,
      hv i (Set.Subset.trans (Finset.coe_subset.mpr Finset.subset_union_right) hi) hx'⟩
  let : Nontrivial (IrreducibleComponent X) := by
    let : Fintype (IrreducibleComponent X) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hc
    exact Fintype.one_lt_card_iff_nontrivial.mp (not_le.mp hc)
  obtain ⟨z, hz, hm⟩ := meet Z
  obtain ⟨x, rfl⟩ := hr.ge hz
  obtain ⟨a, ha, hu⟩ := retain_two ht x (Or.inr hm)
  exact ⟨a, ha, fun i hi => ⟨j, hj, hg, hr, hu i hi (Or.inr hm)⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.RationalTree
