import Papers.WP.Proof.AlgebraicGeometry.ActualTreeFixedLeaves
import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionClassification

/-! The incidence tree of the actual irreducible components and their overlap points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SimpleGraph
open WP.Geometry.ComponentStability WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.RationalTree

variable (X : Scheme.{0})

abbrev Vertex := IrreducibleComponent X ⊕ ↥(irreducibleComponentOverlap X)

/-- Vertices are components or actual points common to distinct components. -/
def graph : SimpleGraph (Vertex X) where
  Adj
    | .inl Z, .inr x => x.val ∈ Z.val
    | .inr x, .inl Z => x.val ∈ Z.val
    | _, _ => False
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

variable {X}

private theorem exists_component (x : X) : ∃ Z : IrreducibleComponent X, x ∈ Z.val := by
  have hx : x ∈ ⋃₀ irreducibleComponents ↥X := by
    rw [sUnion_irreducibleComponents]
    exact Set.mem_univ _
  obtain ⟨Z, hZ, hz⟩ := hx
  exact ⟨⟨Z, hZ⟩, hz⟩

private theorem reach [Finite (IrreducibleComponent X)] [ConnectedSpace ↥X]
    (A B : IrreducibleComponent X) :
    (graph X).Reachable (.inl A) (.inl B) := by
  classical
  let p (Z : IrreducibleComponent X) := (graph X).Reachable (.inl A) (.inl Z)
  let u := ⋃ Z : {Z // p Z}, Z.val.val
  let v := ⋃ Z : {Z // ¬p Z}, Z.val.val
  have hu : IsClosed u := isClosed_iUnion_of_finite fun Z =>
    isClosed_of_mem_irreducibleComponents _ Z.val.property
  have hv : IsClosed v := isClosed_iUnion_of_finite fun Z =>
    isClosed_of_mem_irreducibleComponents _ Z.val.property
  have huv : Set.univ ⊆ u ∪ v := by
    intro x _
    obtain ⟨Z, hZ⟩ := exists_component x
    by_cases h : p Z
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨Z, h⟩, hZ⟩)
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨Z, h⟩, hZ⟩)
  by_contra h
  obtain ⟨a, ha⟩ := A.property.1.1
  obtain ⟨b, hb⟩ := B.property.1.1
  obtain ⟨x, _, hx, hy⟩ := isPreconnected_closed_iff.mp isPreconnected_univ u v hu hv huv
    ⟨a, trivial, Set.mem_iUnion.mpr ⟨⟨A, Reachable.refl _⟩, ha⟩⟩
    ⟨b, trivial, Set.mem_iUnion.mpr ⟨⟨B, h⟩, hb⟩⟩
  obtain ⟨C, hc⟩ := Set.mem_iUnion.mp hx
  obtain ⟨D, hd⟩ := Set.mem_iUnion.mp hy
  have hne : C.val ≠ D.val := fun e => D.property (e ▸ C.property)
  let z : irreducibleComponentOverlap X := ⟨x, C.val, D.val, hne, hc, hd⟩
  have h₁ : (graph X).Adj (.inl C.val) (.inr z) := hc
  have h₂ : (graph X).Adj (.inr z) (.inl D.val) := hd
  exact D.property (C.property.trans (h₁.reachable.trans h₂.reachable))

theorem connected [Finite (IrreducibleComponent X)] [ConnectedSpace ↥X] :
    (graph X).Connected := by
  obtain ⟨Z, _⟩ := exists_component (Classical.choice (inferInstance : Nonempty ↥X))
  let : Nonempty (Vertex X) := ⟨.inl Z⟩
  have h (x : Vertex X) : (graph X).Reachable (.inl Z) x := by
    cases x with
    | inl W => exact reach Z W
    | inr x =>
      obtain ⟨W, hw⟩ := exists_component x.val
      exact (reach Z W).trans (Adj.reachable (show (graph X).Adj (.inl W) (.inr x) from hw))
  exact ⟨fun a b => (h a).symm.trans (h b)⟩

private theorem edge_bound [Finite (IrreducibleComponent X)]
    [Finite ↥(irreducibleComponentOverlap X)] :
    Nat.card ↥(graph X).edgeSet ≤ Nat.card (Sigma (actualOverlapBranches X)) := by
  let f : Sigma (actualOverlapBranches X) → (graph X).edgeSet := fun z =>
    ⟨s(.inl z.2.val, .inr z.1), ((graph X).mem_edgeSet).mpr z.2.property⟩
  apply Nat.card_le_card_of_surjective f
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [mem_edgeSet] at he
    cases a with
    | inl A =>
      cases b with
      | inl _ => exact False.elim he
      | inr x => exact ⟨⟨x, ⟨A, he⟩⟩, rfl⟩
    | inr x =>
      cases b with
      | inl A => exact ⟨⟨x, ⟨A, he⟩⟩, Subtype.ext Sym2.eq_swap⟩
      | inr _ => exact False.elim he

private theorem incidence_count [Finite (IrreducibleComponent X)]
    [Finite ↥(irreducibleComponentOverlap X)] :
    Nat.card (Sigma (actualOverlapBranches X)) =
      Nat.card (Sigma (actualOverlapExtraBranches X)) +
        Nat.card ↥(irreducibleComponentOverlap X) := by
  classical
  let N := irreducibleComponentOverlap X
  let : Fintype ↥N := Fintype.ofFinite _
  let : ∀ x, Fintype (actualOverlapBranches X x) := fun x => Fintype.ofFinite _
  let : ∀ x, Fintype (actualOverlapExtraBranches X x) := fun x => Fintype.ofFinite _
  have hs (x : ↥N) : Fintype.card (actualOverlapBranches X x) =
      Fintype.card (actualOverlapExtraBranches X x) + 1 := by
    simpa only [Fintype.card_option] using
      (Fintype.card_congr (Equiv.optionSubtypeNe (actualOverlapAnchor X x))).symm
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_sigma, Fintype.card_sigma]
  simp only [hs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one]

/-- Vanishing of the genus exhausts the entire incidence budget by connectivity. -/
theorem isTree {K : Type} [Field K] [IsReduced X] [ConnectedSpace ↥X]
    {n : ℕ} {q : X ⟶ Spec (CommRingCat.of K)}
    {s : Fin n → (Spec (CommRingCat.of K) ⟶ X)}
    (h : PrestableFieldFibre q 0) (hs : RationalComponentStable q s) :
    (graph X).IsTree := by
  obtain ⟨hC, hN, hCl⟩ := actual_prestable_fibre_finite_componentOverlaps h
  let : Finite (IrreducibleComponent X) := hC
  let : Finite ↥(irreducibleComponentOverlap X) := hN.to_subtype
  obtain ⟨Z, _⟩ := exists_component (Classical.choice (inferInstance : Nonempty ↥X))
  let : Nonempty (IrreducibleComponent X) := ⟨Z⟩
  have hB := actualTrinionBranchRankBudget
    (actualRationalComponentDefectGlobalConstants hs)
    (actualRationalComponentDefectGlobalConstants_surjective hs h)
    (actualRationalComponentDefectGlobalConstants_one hs)
    (actualRationalComponentExtraBranchGlobalSections hs hN hCl)
    (actualRationalComponentExtraBranchGlobalSections_injective hs hN hCl)
  have hc := connected (X := X)
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  have hb := edge_bound (X := X)
  rw [incidence_count] at hb
  unfold Vertex
  rw [Nat.card_sum]
  omega

end WP.AlgebraicGeometry.MarkedCurves.RationalTree
