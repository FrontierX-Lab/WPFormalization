import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNoTriplePoint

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


variable [Finite (IrreducibleComponent X)] [ConnectedSpace ↥X]

/-- The two sides of any partition of the irreducible components intersect. -/
theorem crossing (P : IrreducibleComponent X → Prop) (h : ∃ A, P A) (k : ∃ B, ¬P B) :
    ∃ A B, P A ∧ ¬ P B ∧ ∃ x : X, x ∈ A.val ∧ x ∈ B.val := by
  classical
  let U := ⋃ A : {A // P A}, A.val.val
  let V := ⋃ B : {B // ¬P B}, B.val.val
  have hu : IsClosed U :=
    isClosed_iUnion_of_finite (fun A => isClosed_of_mem_irreducibleComponents _ A.val.property)
  have hv : IsClosed V :=
    isClosed_iUnion_of_finite (fun B => isClosed_of_mem_irreducibleComponents _ B.val.property)
  have hcov : Set.univ ⊆ U ∪ V := by
    intro x _
    let W : IrreducibleComponent X := ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩
    have hx : x ∈ W.val := mem_irreducibleComponent
    by_cases e : P W
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨W, e⟩, hx⟩)
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨W, e⟩, hx⟩)
  obtain ⟨A, ha⟩ := h
  obtain ⟨B, hb⟩ := k
  obtain ⟨x, hx⟩ := A.property.1.1
  obtain ⟨y, hy⟩ := B.property.1.1
  obtain ⟨z, _, hz, hw⟩ := isPreconnected_closed_iff.mp isPreconnected_univ U V hu hv hcov
    ⟨x, trivial, Set.mem_iUnion.mpr ⟨⟨A, ha⟩, hx⟩⟩
    ⟨y, trivial, Set.mem_iUnion.mpr ⟨⟨B, hb⟩, hy⟩⟩
  obtain ⟨C, hc⟩ := Set.mem_iUnion.mp hz
  obtain ⟨D, hd⟩ := Set.mem_iUnion.mp hw
  exact ⟨C.val, D.val, C.property, D.property, z, hc, hd⟩

/-- Every connected nodal curve with at least three components has a component
with two distinct attaching points. -/
theorem middle [IsLocallyNoetherian X] (h : AtWorstNodal q)
    (hc : 3 ≤ Nat.card (IrreducibleComponent X)) :
    ∃ Z : IrreducibleComponent X, (Z.val ∩ otherComponentSet Z.val).Nontrivial := by
  classical
  let C := IrreducibleComponent X
  let : Fintype C := Fintype.ofFinite _
  change 3 ≤ Nat.card C at hc
  rw [Nat.card_eq_fintype_card] at hc
  let : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨D, E, hde⟩ := exists_pair_ne C
  obtain ⟨A, B, ha, hb, x, hx, hx'⟩ :=
    crossing (fun Z => Z = D) ⟨D, rfl⟩ ⟨E, hde.symm⟩
  have hab : A ≠ B := fun e => hb (e.symm.trans ha)
  have hk : ∃ W : C, ¬(W = A ∨ W = B) := by
    by_contra! H
    have hu : (Finset.univ : Finset C) ⊆ {A, B} := by
      intro W _
      simpa using H W
    have hk := Finset.card_le_card hu
    rw [Finset.card_univ, Finset.card_pair hab] at hk
    omega
  obtain ⟨F, G, hf, hg, y, hy, hy'⟩ :=
    crossing (fun Z => Z = A ∨ Z = B) ⟨A, Or.inl rfl⟩ hk
  have hxy : x ≠ y := by
    intro he
    subst y
    exact hg (((no_triple h x A B G hx hx' hy').resolve_left hab).imp Eq.symm Eq.symm)
  have ha' : G ≠ A := fun e => hg (Or.inl e)
  have hb' : G ≠ B := fun e => hg (Or.inr e)
  rcases hf with rfl | rfl
  · exact ⟨_, x, ⟨hx, B.val, B.property, fun e => hab (Subtype.ext e.symm), hx'⟩,
      y, ⟨hy, G.val, G.property, fun e => ha' (Subtype.ext e), hy'⟩, hxy⟩
  exact ⟨_, x, ⟨hx', A.val, A.property, fun e => hab (Subtype.ext e), hx⟩,
    y, ⟨hy, G.val, G.property, fun e => hb' (Subtype.ext e), hy'⟩, hxy⟩

end WP.AlgebraicGeometry.MarkedCurves.RationalTree
