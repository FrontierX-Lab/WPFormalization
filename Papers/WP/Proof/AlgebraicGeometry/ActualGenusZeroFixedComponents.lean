import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroIncidenceTree

/-! A marked automorphism fixes every component and every intersection on a rational tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SimpleGraph
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine

open WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves.RationalTree

variable {X : Scheme.{0}} (e : X ≅ X)

/-- The permutation on components given by an actual scheme isomorphism. -/
def move (Z : IrreducibleComponent X) : IrreducibleComponent X :=
  ⟨e.inv ⁻¹' Z.val, preimage_mem_irreducibleComponents Z.property e.inv.isOpenEmbedding
    (by rw [Set.range_eq_univ.mpr e.inv.surjective, Set.inter_univ]; exact Z.property.1.1)⟩

private theorem move_injective : Function.Injective (move e) :=
  fun _ _ h => Subtype.ext (Set.preimage_injective.mpr e.inv.surjective
    (congrArg Subtype.val h))

theorem mem_move {Z : IrreducibleComponent X} {x : X} (h : x ∈ Z.val) :
    e.hom x ∈ (move e Z).val := by
  change e.inv (e.hom x) ∈ Z.val
  rw [← Scheme.Hom.comp_apply, e.hom_inv_id]
  exact h

private def movePoint (x : irreducibleComponentOverlap X) : irreducibleComponentOverlap X :=
  ⟨e.hom x.val, by
    obtain ⟨A, B, h, ha, hb⟩ := x.property
    exact ⟨move e A, move e B, (move_injective e).ne h, mem_move e ha, mem_move e hb⟩⟩

private def act : Vertex X → Vertex X := Sum.map (move e) (movePoint e)

private theorem injective : Function.Injective (act e) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (move_injective e (Sum.inl.inj h))
  · exact False.elim (Sum.inl_ne_inr h)
  · exact False.elim (Sum.inr_ne_inl h)
  · exact congrArg Sum.inr (Subtype.ext (e.hom.injective (congrArg Subtype.val (Sum.inr.inj h))))

private theorem adj (x y : Vertex X) (h : (graph X).Adj x y) :
    (graph X).Adj (act e x) (act e y) := by
  cases x with
  | inl Z =>
    cases y with
    | inl _ => exact False.elim h
    | inr z => exact mem_move e (Z := Z) (x := z.val) h
  | inr z =>
    cases y with
    | inr _ => exact False.elim h
    | inl Z => exact mem_move e (Z := Z) (x := z.val) h

variable {K : Type} [Field K] {q : X ⟶ Spec (CommRingCat.of K)}
    {n : ℕ} {s : Fin n → (Spec (CommRingCat.of K) ⟶ X)}
    (hs : RationalComponentStable q s) (hm : ∀ i, s i ≫ e.hom = s i)

include hm in
theorem fix_mark {x : X} (hx : x ∈ markedSet s) : e.hom x = x := by
  obtain ⟨i, z, rfl⟩ := hx
  rw [← Scheme.Hom.comp_apply, hm]

include hm in
private theorem moved_special (Z : IrreducibleComponent X)
    (hZ : move e Z ≠ Z) (j : projectiveLine K ⟶ X) (hj : Set.range j = Z.val)
    {x : projectiveLine K} (hx : x ∈ componentSpecialSet s Z.val j) :
    j x ∈ irreducibleComponentOverlap X := by
  have hz : j x ∈ Z.val := hj ▸ Set.mem_range_self x
  rcases hx with hMark | ⟨W, hW, hw, hxW⟩
  · have hfix := fix_mark e hm hMark
    have h := mem_move e hz
    rw [hfix] at h
    exact ⟨move e Z, Z, hZ, h, hz⟩
  exact ⟨⟨W, hW⟩, Z, fun a => hw (congrArg Subtype.val a), hxW, hz⟩

include hs hm in
private theorem moved_neighbours (v : Vertex X) (h : act e v ≠ v) :
    ∃ a b, (graph X).Adj v a ∧ (graph X).Adj v b ∧ a ≠ b := by
  cases v with
  | inr x =>
    obtain ⟨A, B, hab, ha, hb⟩ := x.property
    exact ⟨.inl A, .inl B, ha, hb, fun e => hab (Sum.inl.inj e)⟩
  | inl Z =>
    obtain ⟨j, hc, _, hj, hk⟩ := hs Z.val Z.property
    have hne : move e Z ≠ Z := fun a => h (congrArg Sum.inl a)
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.one_lt_encard_iff_nontrivial.mp
      (lt_of_lt_of_le (by decide) hk)
    let u : irreducibleComponentOverlap X := ⟨j x, moved_special e hm Z hne j hj hx⟩
    let w : irreducibleComponentOverlap X := ⟨j y, moved_special e hm Z hne j hj hy⟩
    have hmem (t : projectiveLine K) : j t ∈ Z.val := hj ▸ Set.mem_range_self t
    exact ⟨.inr u, .inr w, hmem x, hmem y,
      fun p => hxy (j.injective (congrArg Subtype.val (Sum.inr.inj p)))⟩

include hs hm in
/-- Every vertex of the actual incidence tree is fixed, including unmarked vertices. -/
theorem fixes [IsReduced X] [ConnectedSpace ↥X] (h : PrestableFieldFibre q 0) :
    (∀ Z, move e Z = Z) ∧ ∀ x ∈ irreducibleComponentOverlap X, e.hom x = x := by
  obtain ⟨hC, hN, _⟩ := actual_prestable_fibre_finite_componentOverlaps h
  let : Finite (IrreducibleComponent X) := hC
  let : Finite ↥(irreducibleComponentOverlap X) := hN.to_subtype
  have hfix := tree_fix_of_moved (isTree h hs) (act e) (injective e) (adj e)
    (moved_neighbours e hs hm)
  exact ⟨fun Z => Sum.inl.inj (hfix (.inl Z)),
    fun x hx => congrArg Subtype.val (Sum.inr.inj (hfix (.inr ⟨x, hx⟩)))⟩

end WP.AlgebraicGeometry.MarkedCurves.RationalTree
