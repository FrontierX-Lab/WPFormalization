import Papers.WP.Proof.AlgebraicGeometry.ActualFiveMarkedParameterSpecialization

/-! The three-component boundary of a five-marked rational curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints

namespace WP.AlgebraicGeometry.MarkedCurves.RationalTree

variable {X : Scheme.{0}} {K : Type} [Field K]
    {q : X ⟶ Spec (CommRingCat.of K)} {s : Fin 5 → (Spec (CommRingCat.of K) ⟶ X)}

/-- The actual components and the two distinct points where they meet. -/
structure Chain (X : Scheme.{0}) where
  left : IrreducibleComponent X
  middle : IrreducibleComponent X
  right : IrreducibleComponent X
  left_ne : left ≠ middle
  right_ne : right ≠ middle
  separate : Disjoint left.val right.val
  components : ∀ Z : IrreducibleComponent X, Z = left ∨ Z = middle ∨ Z = right
  x : X
  y : X
  xl : x ∈ left.val
  xm : x ∈ middle.val
  ym : y ∈ middle.val
  yr : y ∈ right.val
  only : ∀ z ∈ irreducibleComponentOverlap X, z = x ∨ z = y

theorem Chain.ne (P : Chain X) : P.x ≠ P.y :=
  fun e => Set.disjoint_left.mp P.separate P.xl (e.symm ▸ P.yr)

def Chain.flip (P : Chain X) : Chain X where
  left := P.right
  middle := P.middle
  right := P.left
  left_ne := P.right_ne
  right_ne := P.left_ne
  separate := P.separate.symm
  components Z := by
    rcases P.components Z with h | h | h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
    exact .inl h
  x := P.y
  y := P.x
  xl := P.yr
  xm := P.ym
  ym := P.xm
  yr := P.xl
  only z hz := (P.only z hz).symm

/-- At three components the genus bound leaves room for at most two attaching points. -/
theorem overlap_le_two [IsReduced X] [Nonempty ↥X]
    (h : PrestableFieldFibre q 0) (ht : RationalComponentStable q s)
    (hc : Nat.card (IrreducibleComponent X) = 3) :
    (irreducibleComponentOverlap X).ncard ≤ 2 := by
  obtain ⟨hC, hN, _⟩ := actual_prestable_fibre_finite_componentOverlaps h
  let : Finite (IrreducibleComponent X) := hC
  let : Finite ↥(irreducibleComponentOverlap X) := hN.to_subtype
  have he := (component_bound h ht).2
  let f : Sigma (actualOverlapExtraBranches X) → ↥(irreducibleComponentOverlap X) := Sigma.fst
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨A, B, hAB, hA, hB⟩ := z.property
    by_cases e : (⟨A, hA⟩ : actualOverlapBranches X z) = actualOverlapAnchor X z
    · exact ⟨⟨z, ⟨⟨B, hB⟩, fun w => hAB (congrArg Subtype.val (e.trans w.symm))⟩⟩, rfl⟩
    exact ⟨⟨z, ⟨⟨A, hA⟩, e⟩⟩, rfl⟩
  have hl := Nat.card_le_card_of_surjective f hf
  change Nat.card ↥(irreducibleComponentOverlap X) ≤ 2
  omega

theorem chain_exists [IsReduced X] [ConnectedSpace ↥X]
    (h : PrestableFieldFibre q 0) (ht : RationalComponentStable q s)
    (hc : Nat.card (IrreducibleComponent X) = 3) : Nonempty (Chain X) := by
  obtain ⟨hC, hN, _⟩ := actual_prestable_fibre_finite_componentOverlaps h
  let : Finite (IrreducibleComponent X) := hC
  let : IsProper q := h.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  obtain ⟨M, x, ⟨hx, A', hA', ha, hx'⟩, y, ⟨hy, B', hB', hb, hy'⟩, hxy⟩ :=
    middle h.nodal hc.ge
  let A : IrreducibleComponent X := ⟨A', hA'⟩
  let B : IrreducibleComponent X := ⟨B', hB'⟩
  have h₁ : A ≠ M := fun e => ha (congrArg Subtype.val e)
  have h₂ : B ≠ M := fun e => hb (congrArg Subtype.val e)
  have ho : ∀ z ∈ irreducibleComponentOverlap X, z = x ∨ z = y := by
    have hs : {x, y} ⊆ irreducibleComponentOverlap X :=
      Set.insert_subset ⟨A, M, h₁, hx', hx⟩
        (Set.singleton_subset_iff.mpr ⟨B, M, h₂, hy', hy⟩)
    have he := Set.eq_of_subset_of_ncard_le hs
      (by rw [Set.ncard_pair hxy]; exact overlap_le_two h ht hc) hN
    exact fun z hz => Set.mem_insert_iff.mp (he.symm ▸ hz : z ∈ ({x, y} : Set X))
  have hcov (Z : IrreducibleComponent X) : Z = A ∨ Z = M ∨ Z = B := by
    by_cases hZ : Z = M
    · exact .inr (.inl hZ)
    obtain ⟨C, D, hC', hD, z, hz, hz'⟩ :=
      crossing (fun W => W = Z) ⟨Z, rfl⟩ ⟨M, Ne.symm hZ⟩
    subst C
    rcases ho z ⟨Z, D, Ne.symm hD, hz, hz'⟩ with rfl | rfl
    · exact .inl (((no_triple h.nodal _ Z M A hz hx hx').resolve_left hZ).resolve_right h₁.symm)
    exact .inr (.inr
      (((no_triple h.nodal _ Z M B hz hy hy').resolve_left hZ).resolve_right h₂.symm))
  have hAB : A ≠ B := by
    intro e
    have he : (Set.univ : Set (IrreducibleComponent X)) ⊆ {A, M} := by
      intro Z _
      rcases hcov Z with hZ | hZ | hZ
      · exact .inl hZ
      · exact .inr hZ
      exact .inl (hZ.trans e.symm)
    have hu := Set.ncard_le_ncard he
    rw [Set.ncard_univ, Set.ncard_pair h₁, hc] at hu
    omega
  refine ⟨⟨A, M, B, h₁, h₂, ?_, hcov, x, y, hx', hx, hy, hy', ho⟩⟩
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hm : z ∈ M.val := by
    rcases ho z ⟨A, B, hAB, hz, hz'⟩ with rfl | rfl
    · exact hx
    exact hy
  exact ((no_triple h.nodal z A B M hz hz' hm).resolve_left hAB).elim h₁ h₂

end WP.AlgebraicGeometry.MarkedCurves.RationalTree
