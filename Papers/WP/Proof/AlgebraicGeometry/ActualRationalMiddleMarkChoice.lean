import Papers.WP.Proof.AlgebraicGeometry.ActualNodalMiddleComponent

/-! Stable five-label selections on rational fibres. -/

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


/-- Retain at most one original mark on a middle component. -/
theorem choose_middle (h : RationalComponentStable q s) (Z : IrreducibleComponent X)
    (he : (Z.val ∩ otherComponentSet Z.val).Nontrivial) :
    ∃ l : Finset (Fin n), l.card ≤ 1 ∧
      ∀ {m : ℕ} (i : Fin m ↪ Fin n), (↑l : Set (Fin n)) ⊆ Set.range i →
        ∃ j : projectiveLine K ⟶ X, IsClosedImmersion j ∧
          j ≫ q = lineStructureMorphism K ∧ Set.range j = Z.val ∧
          3 ≤ (componentSpecialSet (s ∘ i) Z.val j).encard := by
  classical
  obtain ⟨j, hj, hg, hr, ht⟩ := h Z.val Z.property
  obtain ⟨u, ⟨hu, hu'⟩, v, ⟨hv, hv'⟩, huv⟩ := he
  obtain ⟨x, rfl⟩ := hr.ge hu
  obtain ⟨y, rfl⟩ := hr.ge hv
  have hxy : x ≠ y := fun e => huv (congrArg j e)
  have hw : ¬ componentSpecialSet s Z.val j ⊆ ({x, y} : Set (projectiveLine K)) := by
    intro hs
    have hh := ht.trans (Set.encard_mono hs)
    rw [Set.encard_pair hxy] at hh
    exact (show ¬(3 : ENat) ≤ 2 by decide) hh
  obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp hw
  have H : ∃ l : Finset (Fin n), l.card ≤ 1 ∧ ∀ {m : ℕ} (i : Fin m ↪ Fin n),
      (↑l : Set (Fin n)) ⊆ Set.range i → z ∈ componentSpecialSet (s ∘ i) Z.val j := by
    rcases hz with ⟨k, a, ha⟩ | h
    · refine ⟨{k}, by simp, ?_⟩
      intro m i hi
      obtain ⟨b, hb⟩ := hi (show k ∈ ({k} : Finset (Fin n)) by simp)
      exact Or.inl ⟨b, a, (congrArg (fun t => s t a) hb).trans ha⟩
    exact ⟨∅, by simp, fun _ _ => Or.inr h⟩
  obtain ⟨l, hl, H⟩ := H
  refine ⟨l, hl, ?_⟩
  intro m i hi
  refine ⟨j, hj, hg, hr, ?_⟩
  have hm : insert z ({x, y} : Set (projectiveLine K)) ⊆
      componentSpecialSet (s ∘ i) Z.val j := by
    rintro _ (rfl | rfl | g)
    · exact H i hi
    · exact Or.inr hu'
    rcases g with ⟨⟩
    exact Or.inr hv'
  have hh := Set.encard_mono hm
  rw [Set.encard_insert_of_notMem hz', Set.encard_pair hxy] at hh
  exact hh

/-- Retain five labels if the original nodal rational curve has at most three
components. For a reducible curve with more components the same argument needs at most
two per component, with one saved on a middle component. -/
theorem choose_stable_subset [Finite (IrreducibleComponent X)] [ConnectedSpace ↥X]
    [IsLocallyNoetherian X] (h : RationalComponentStable q s) (hnodal : AtWorstNodal q)
    {m : ℕ} (hm : m ≤ n) (h3 : 3 ≤ m)
    (hc : 2 * Nat.card (IrreducibleComponent X) ≤ m + 1)
    (h2 : Nat.card (IrreducibleComponent X) = 2 → 4 ≤ m) :
    ∃ i : Fin m ↪ Fin n, RationalComponentStable q (s ∘ i) := by
  classical
  let C := IrreducibleComponent X
  let : Fintype C := Fintype.ofFinite _
  let cost (Z : C) : ℕ := if (Z.val ∩ otherComponentSet Z.val).Nontrivial then 1 else
    if Nat.card C ≤ 1 then 3 else 2
  have ex (Z : C) : ∃ l : Finset (Fin n), l.card ≤ cost Z ∧
      ∀ {k : ℕ} (i : Fin k ↪ Fin n), (↑l : Set (Fin n)) ⊆ Set.range i →
        ∃ j : projectiveLine K ⟶ X, IsClosedImmersion j ∧
          j ≫ q = lineStructureMorphism K ∧ Set.range j = Z.val ∧
          3 ≤ (componentSpecialSet (s ∘ i) Z.val j).encard := by
    unfold cost
    split
    · exact choose_middle h Z (by assumption)
    exact choose_component h Z
  choose l hl hp using ex
  let L := Finset.univ.biUnion l
  have hL : L.card ≤ m := by
    have hs : (∑ Z, (l Z).card) ≤ ∑ Z, cost Z := Finset.sum_le_sum (fun Z _ => hl Z)
    apply (Finset.card_biUnion_le.trans hs).trans
    let r := if Nat.card C ≤ 1 then 3 else 2
    have hh (Z : C) : cost Z ≤ r := by unfold cost r; split_ifs <;> omega
    have he : (∑ _Z : C, r) = Nat.card C * r := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    change 2 * Nat.card C ≤ m + 1 at hc
    change Nat.card C = 2 → 4 ≤ m at h2
    by_cases hc' : 3 ≤ Nat.card C
    · obtain ⟨Z, hz⟩ := middle hnodal hc'
      have hlt : cost Z < r := by unfold cost r; rw [ite_eq_left hz]; split <;> omega
      have hsum := Finset.sum_lt_sum (fun Z _ => hh Z) ⟨Z, Finset.mem_univ Z, hlt⟩
      rw [he] at hsum
      unfold r at hsum
      split_ifs at hsum <;> omega
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun Z _ => hh Z)
    rw [he] at hsum
    unfold r at hsum
    split_ifs at hsum <;> omega
  obtain ⟨U, hU, _, hu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ L) hL
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hm)
  let e := (Finset.equivFinOfCardEq hu).symm
  let i : Fin m ↪ Fin n := ⟨fun x => (e x).val, Subtype.val_injective.comp e.injective⟩
  refine ⟨i, fun Z hZ => hp ⟨Z, hZ⟩ i ?_⟩
  intro a ha
  have hw : a ∈ U := hU (Finset.mem_biUnion.mpr ⟨⟨Z, hZ⟩, Finset.mem_univ _, ha⟩)
  exact ⟨e.symm ⟨a, hw⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

end WP.AlgebraicGeometry.MarkedCurves.RationalTree
