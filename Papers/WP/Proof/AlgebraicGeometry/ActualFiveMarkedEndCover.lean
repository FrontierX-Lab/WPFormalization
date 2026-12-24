import Papers.WP.Proof.AlgebraicGeometry.ActualFiveMarkedOrderedChain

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

namespace Chain

variable (P : Chain X) [IsNoetherian X]

local notation "Y" => otherComponentsSubscheme P.middle.val
local notation "j" => otherComponentsι P.middle.val
local notation "L" => projectiveLine K

/-- The complement of the middle component, with its reduced closed structure,
is the disjoint union of the two end components. -/
theorem end_cover (a b : L ⟶ X) [IsClosedImmersion a] [IsClosedImmersion b]
    (ha : Set.range a = P.left.val) (hb : Set.range b = P.right.val) :
    ∃ i k : L ⟶ Y, i ≫ j = a ∧ k ≫ j = b ∧
      IsPushout (pullback.fst i k) (pullback.snd i k) i k ∧ IsEmpty ↥(pullback i k) := by
  let : IsReduced (L) := WP.Geometry.ProjectiveLineGeometry.projectiveLine_reduced K
  let : IsReduced (Y) := vanishingIdeal_subscheme_isReduced (otherComponentsClosed P.middle.val)
  have he : Set.range (j) = Set.range a ∪ Set.range b := by
    rw [range_otherComponentsι, P.other, ha, hb]
  obtain ⟨i, hi⟩ := reducedClosedImmersion_exists_lift_of_range_subset a (j)
    (he.symm ▸ Set.subset_union_left)
  obtain ⟨k, hk⟩ := reducedClosedImmersion_exists_lift_of_range_subset b (j)
    (he.symm ▸ Set.subset_union_right)
  have : IsClosedImmersion i := by
    have : IsClosedImmersion (i ≫ j) := by rw [hi]; infer_instance
    exact IsClosedImmersion.of_comp i (j)
  have : IsClosedImmersion k := by
    have : IsClosedImmersion (k ≫ j) := by rw [hk]; infer_instance
    exact IsClosedImmersion.of_comp k (j)
  refine ⟨i, k, hi, hk, reducedClosedUnion_isPushout i k ?_, ⟨fun z => ?_⟩⟩
  · refine Set.eq_univ_of_forall fun t => ?_
    have ht : j t ∈ Set.range a ∪ Set.range b := he ▸ Set.mem_range_self t
    rcases ht with ⟨x, hx⟩ | ⟨x, hx⟩
    · left
      refine ⟨x, (j).injective ?_⟩
      change (i ≫ j) x = _
      rwa [hi]
    right
    refine ⟨x, (j).injective ?_⟩
    change (k ≫ j) x = _
    rwa [hk]
  have hw : pullback.fst i k ≫ a = pullback.snd i k ≫ b := by
    rw [← hi, ← hk, pullback.condition_assoc]
  exact Set.disjoint_left.mp P.separate (ha.le (Set.mem_range_self (pullback.fst i k z)))
    (hb.le ⟨pullback.snd i k z, congrArg (fun f => f z) hw.symm⟩)

theorem ends_desc {Z : Scheme.{0}} (a b : L ⟶ X) [IsClosedImmersion a] [IsClosedImmersion b]
    (ha : Set.range a = P.left.val) (hb : Set.range b = P.right.val)
    (x y : L ⟶ Z) :
    ∃ (i k : L ⟶ Y) (d : Y ⟶ Z), i ≫ j = a ∧ k ≫ j = b ∧ i ≫ d = x ∧ k ≫ d = y ∧
      ∀ {W : Scheme.{0}} (f g : Y ⟶ W), i ≫ f = i ≫ g → k ≫ f = k ≫ g → f = g := by
  obtain ⟨i, k, hi, hk, h, he⟩ := P.end_cover a b ha hb
  have hw : pullback.fst i k ≫ x = pullback.snd i k ≫ y := by
    let U : (pullback i k).OpenCover := .mkOfCovers Empty (fun _ => pullback i k)
      (fun _ => 𝟙 _) (fun z => (he.false z).elim) (fun _ => inferInstance)
    apply Scheme.Cover.hom_ext U
    intro t
    exact Empty.elim t
  exact ⟨i, k, h.desc x y hw, hi, hk, h.inl_desc _ _ _, h.inr_desc _ _ _,
    fun _ _ hx hy => h.hom_ext hx hy⟩

end Chain

end WP.AlgebraicGeometry.MarkedCurves.RationalTree
