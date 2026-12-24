import Papers.WP.Proof.AlgebraicGeometry.ActualStableFourMarkedPushout

/-! Each component of a stable rational four-pointed boundary curve carries two marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
namespace WP.AlgebraicGeometry.MarkedCurves.RationalTree

variable {X : Scheme.{0}} {K : Type} [Field K]
    {q : X ⟶ Spec (CommRingCat.of K)} {s : Fin 4 → (Spec (CommRingCat.of K) ⟶ X)}

/-- Ordered component with the first coordinate at the node and two others at marks. -/
structure Branch (P : Pair X) (q : X ⟶ Spec (CommRingCat.of K))
    (s : Fin 4 → (Spec (CommRingCat.of K) ⟶ X)) where
  line : projectiveLine K ⟶ X
  closed : IsClosedImmersion line
  range : Set.range line = P.left.val
  base : line ≫ q = lineStructureMorphism K
  node : (specialPoint K 0 ≫ line) (IsLocalRing.closedPoint K) = P.node
  nodeOver : specialPoint K 0 ≫ line ≫ q = 𝟙 _
  a : Fin 4
  b : Fin 4
  ne : a ≠ b
  first : specialPoint K 1 ≫ line = s a
  second : specialPoint K 2 ≫ line = s b
  firstAway : s a (IsLocalRing.closedPoint K) ≠ P.node
  secondAway : s b (IsLocalRing.closedPoint K) ≠ P.node

variable (P : Pair X) (j : projectiveLine K ⟶ X) [IsClosedImmersion j]
    (hr : Set.range j = P.left.val) (x : projectiveLine K) (hx : j x = P.node)

include hr hx in
private theorem special_mark {y : projectiveLine K}
    (hy : y ∈ componentSpecialSet s P.left.val j) (hne : y ≠ x) :
    ∃ i, s i (IsLocalRing.closedPoint K) = j y := by
  rcases hy with ⟨i, t, ht⟩ | ⟨W, hW, hne', hW'⟩
  · exact ⟨i, (congrArg (s i) (Subsingleton.elim _ t)).trans ht⟩
  have hb : j y ∈ irreducibleComponentOverlap X :=
    ⟨⟨W, hW⟩, P.left, fun a => hne' (congrArg Subtype.val a), hW',
      hr.le (Set.mem_range_self _)⟩
  exact False.elim (hne (j.injective ((P.only _ hb).trans hx.symm)))

variable (h : PrestableFieldFibre q 0) (hs : ∀ i, s i ≫ q = 𝟙 _)

include hr h hs in
private theorem special_closed {y : projectiveLine K}
    (hy : y ∈ componentSpecialSet s P.left.val j) : IsClosed {y} := by
  have hc : IsClosed {j y} := by
    rcases hy with ⟨i, z, he⟩ | ⟨W, hW, hne, hw⟩
    · have : IsClosedImmersion (s i) := isClosedImmersion_of_comp_eq_id q _ (hs i)
      rw [← he, ← Set.image_singleton]
      exact (s i).isClosedMap _ isClosed_singleton
    exact (actual_prestable_fibre_finite_componentOverlaps h).2.2 _
      ⟨⟨W, hW⟩, P.left, fun a => hne (congrArg Subtype.val a), hw,
        hr.le (Set.mem_range_self _)⟩
  have he := hc.preimage j.continuous
  rwa [← Set.image_singleton, Set.preimage_image_eq _ j.injective] at he

include h hs in
/-- Normalize one component by its node and the two actual marked sections away from it. -/
theorem branch_exists [IsAlgClosed K] (ht : RationalComponentStable q s) :
    Nonempty (Branch P q s) := by
  obtain ⟨i, hc, ho, hi, hb⟩ := ht P.left.val P.left.property
  obtain ⟨z, hz⟩ := hi.ge P.nodeLeft
  let S := componentSpecialSet s P.left.val i
  have hZ : z ∈ S := Or.inr ⟨P.right.val, P.right.property, fun a =>
    P.ne (Subtype.ext a.symm), hz.symm ▸ P.nodeRight⟩
  have hn : 1 < (S \ {z}).encard := by
    by_contra! ha
    have he := Set.encard_sdiff_singleton_add_one hZ
    have hr' : S.encard ≤ 1 + 1 := he ▸ add_le_add_left ha 1
    exact (show ¬(3 : ENat) ≤ 1 + 1 by decide) (hb.trans hr')
  obtain ⟨u, hu, v, hv, huv⟩ := Set.one_lt_encard_iff_nontrivial.mp hn
  have hu' : u ≠ z := hu.2
  have hv' : v ≠ z := hv.2
  obtain ⟨a, ha⟩ := special_mark P i hi z hz hu.1 hu'
  obtain ⟨b, hb'⟩ := special_mark P i hi z hz hv.1 hv'
  let w : Fin 3 → projectiveLine K := ![z, u, v]
  have hw : Function.Injective w := by
    intro a b he
    fin_cases a <;> fin_cases b <;>
      simp [w, hu', hv', huv, hu'.symm, hv'.symm, huv.symm] at he ⊢
  have hw' (l : Fin 3) : w l ∈ S := by
    fin_cases l
    · exact hZ
    · exact hu.1
    · exact hv.1
  let p := lineStructureMorphism K
  let : Smooth p := originalProjectiveLine_smooth K
  let : IsProper q := h.proper
  let r (l : Fin 3) := pointOfClosedPoint p (w l) (special_closed P i hi h hs (hw' l))
  have hro (l : Fin 3) : r l ≫ p = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have hrw (l : Fin 3) : r l (IsLocalRing.closedPoint K) = w l := pointOfClosedPoint_apply _ _ _ _
  have hri : Function.Injective r := fun a b e => hw ((hrw a).symm.trans
    ((congrArg (fun m => m (IsLocalRing.closedPoint K)) e).trans (hrw b)))
  obtain ⟨d, ⟨hd, hm⟩, _⟩ := original_projectiveLine_three_point_normalization K r hro hri
  let m := d.inv ≫ i
  have hh (l : Fin 3) : specialPoint K l ≫ m = r l ≫ i := by
    change _ ≫ d.inv ≫ i = _
    rw [← hm l, Category.assoc, d.hom_inv_id_assoc]
  have hg (l : Fin 3) : (r l ≫ i) ≫ q = 𝟙 _ := by
    rw [Category.assoc, ho]
    exact hro l
  have hl (l : Fin 3) (k : Fin 4) (e : s k (IsLocalRing.closedPoint K) = i (w l)) :
      specialPoint K l ≫ m = s k := by
    rw [hh]
    apply ext_of_apply_closedPoint_eq q (hg l) (hs k)
    change i (r l (IsLocalRing.closedPoint K)) = s k (IsLocalRing.closedPoint K)
    rw [hrw, e]
  refine ⟨⟨m, by unfold m; infer_instance, ?_, ?_, ?_, ?_, a, b, ?_, hl 1 a ha, hl 2 b hb',
    ?_, ?_⟩⟩
  · change Set.range (i ∘ d.inv) = _
    rw [Set.range_comp, Set.range_eq_univ.mpr d.inv.surjective, Set.image_univ, hi]
  · rw [show m = d.inv ≫ i from rfl, Category.assoc, ho]
    exact (d.inv_comp_eq).mpr hd.symm
  · rw [hh, Scheme.Hom.comp_apply, hrw]
    exact hz
  · rw [← Category.assoc, hh, hg]
  · intro e
    exact huv (i.injective (ha.symm.trans
      ((congrArg (fun k => s k (IsLocalRing.closedPoint K)) e).trans hb')))
  · rw [ha, ← hz]
    exact i.injective.ne hu'
  · rw [hb', ← hz]
    exact i.injective.ne hv'

end WP.AlgebraicGeometry.MarkedCurves.RationalTree
