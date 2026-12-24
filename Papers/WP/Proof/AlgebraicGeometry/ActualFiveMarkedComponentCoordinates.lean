import Papers.WP.Proof.AlgebraicGeometry.ActualFiveMarkedComponentChain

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

theorem left_only (P : Chain X) (z : X) (hz : z ∈ irreducibleComponentOverlap X)
    (hl : z ∈ P.left.val) : z = P.x :=
  (P.only z hz).resolve_right fun e => Set.disjoint_left.mp P.separate hl (e.symm ▸ P.yr)

theorem other (P : Chain X) :
    otherComponentSet P.middle.val = P.left.val ∪ P.right.val := by
  ext z
  constructor
  · rintro ⟨Z, hZ, e, hz⟩
    rcases P.components ⟨Z, hZ⟩ with he | he | he
    · exact .inl ((congrArg Subtype.val he : Z = P.left.val) ▸ hz)
    · exact (e (congrArg Subtype.val he)).elim
    exact .inr ((congrArg Subtype.val he : Z = P.right.val) ▸ hz)
  rintro (h | h)
  · exact ⟨_, P.left.property, fun e => P.left_ne (Subtype.ext e), h⟩
  exact ⟨_, P.right.property, fun e => P.right_ne (Subtype.ext e), h⟩

variable (Z : IrreducibleComponent X)
    (j : projectiveLine K ⟶ X) [IsClosedImmersion j] (hr : Set.range j = Z.val)
    (h : PrestableFieldFibre q 0) (hs : ∀ i, s i ≫ q = 𝟙 _)

include hr h hs in
private theorem special_closed {y : projectiveLine K}
    (hy : y ∈ componentSpecialSet s Z.val j) : IsClosed {y} := by
  have hc : IsClosed {j y} := by
    rcases hy with ⟨i, z, he⟩ | ⟨W, hW, hne, hw⟩
    · have : IsClosedImmersion (s i) := isClosedImmersion_of_comp_eq_id q _ (hs i)
      rw [← he, ← Set.image_singleton]
      exact (s i).isClosedMap _ isClosed_singleton
    exact (actual_prestable_fibre_finite_componentOverlaps h).2.2 _
      ⟨⟨W, hW⟩, Z, fun a => hne (congrArg Subtype.val a), hw,
        hr.le (Set.mem_range_self _)⟩
  have he := hc.preimage j.continuous
  rwa [← Set.image_singleton, Set.preimage_image_eq _ j.injective] at he

/-- A normalization of a specified closed component using three ordered special points. -/
structure Normalized (q : X ⟶ Spec (CommRingCat.of K))
    (Z : IrreducibleComponent X) (x : Fin 3 → X) where
  line : projectiveLine K ⟶ X
  closed : IsClosedImmersion line
  range : Set.range line = Z.val
  base : line ≫ q = lineStructureMorphism K
  point : ∀ l, (specialPoint K l ≫ line) (IsLocalRing.closedPoint K) = x l
  section_eq : ∀ l, specialPoint K l ≫ line ≫ q = 𝟙 _

include h hs in
theorem normalize [IsAlgClosed K] (i : projectiveLine K ⟶ X) [IsClosedImmersion i]
    (hi : Set.range i = Z.val) (ho : i ≫ q = lineStructureMorphism K)
    (w : Fin 3 → projectiveLine K) (hw : Function.Injective w)
    (hw' : ∀ l, w l ∈ componentSpecialSet s Z.val i) :
    Nonempty (Normalized q Z (fun l => i (w l))) := by
  let p := lineStructureMorphism K
  let : Smooth p := originalProjectiveLine_smooth K
  let : IsProper q := h.proper
  let r (l : Fin 3) := pointOfClosedPoint p (w l) (special_closed Z i hi h hs (hw' l))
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
  refine ⟨⟨m, by unfold m; infer_instance, ?_, ?_, ?_, ?_⟩⟩
  · change Set.range (i ∘ d.inv) = _
    rw [Set.range_comp, Set.range_eq_univ.mpr d.inv.surjective, Set.image_univ, hi]
  · rw [show m = d.inv ≫ i from rfl, Category.assoc, ho]
    exact (d.inv_comp_eq).mpr hd.symm
  · intro l
    rw [hh, Scheme.Hom.comp_apply, hrw]
  intro l
  rw [← Category.assoc, hh, hg]

theorem normalize_mark [IsAlgClosed K] (x : Fin 3 → X) (N : Normalized q Z x) [IsProper q]
    (l : Fin 3) (t : Spec (CommRingCat.of K) ⟶ X)
    (ht : t ≫ q = 𝟙 _) (he : t (IsLocalRing.closedPoint K) = x l) :
    specialPoint K l ≫ N.line = t :=
  ext_of_apply_closedPoint_eq q ((Category.assoc _ _ _).trans (N.section_eq l)) ht
    ((N.point l).trans he.symm)

end Chain

end WP.AlgebraicGeometry.MarkedCurves.RationalTree
