import Papers.WP.Proof.AlgebraicGeometry.ActualStableFourMarkedPair

/-! The two original components are glued scheme-theoretically along one rational point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
namespace WP.AlgebraicGeometry.MarkedCurves.RationalTree

variable {X : Scheme.{0}} {K : Type} [Field K]
    {q : X ⟶ Spec (CommRingCat.of K)} {s : Fin 4 → (Spec (CommRingCat.of K) ⟶ X)}

open Scheme.IdealSheafData

private theorem otherIso [IsNoetherian X] (P : Pair X)
    (b : projectiveLine K ⟶ X) [IsClosedImmersion b] (hb : Set.range b = P.right.val) :
    ∃ e : projectiveLine K ≅ otherComponentsSubscheme P.left.val,
      e.hom ≫ otherComponentsι P.left.val = b := by
  let : IsReduced (projectiveLine K) := WP.Geometry.ProjectiveLineGeometry.projectiveLine_reduced K
  let j := otherComponentsι P.left.val
  let : IsReduced (otherComponentsSubscheme P.left.val) :=
    vanishingIdeal_subscheme_isReduced (otherComponentsClosed P.left.val)
  have hr : Set.range j = Set.range b :=
    (range_otherComponentsι P.left.val).trans (P.other.trans hb.symm)
  obtain ⟨u, hu⟩ := reducedClosedImmersion_exists_lift_of_range_subset b j hr.symm.le
  obtain ⟨v, hv⟩ := reducedClosedImmersion_exists_lift_of_range_subset j b hr.le
  refine ⟨⟨u, v, ?_, ?_⟩, hu⟩
  · apply (cancel_mono b).mp
    rw [Category.assoc, hv, hu, Category.id_comp]
  apply (cancel_mono j).mp
  rw [Category.assoc, hu, hv, Category.id_comp]

/-- The node is reduced by nodality on the actual intersection with the remaining
component. Thus the gluing square, with ordered branches, is a pushout of schemes. -/
theorem Pair.pushout [IsReduced X] (P : Pair X) (h : PrestableFieldFibre q 0)
    (a b : projectiveLine K ⟶ X) [IsClosedImmersion a] [IsClosedImmersion b]
    (ha : Set.range a = P.left.val) (hb : Set.range b = P.right.val)
    (t : Spec (CommRingCat.of K) ⟶ projectiveLine K) (ht : t ≫ a = t ≫ b)
    (hg : t ≫ a ≫ q = 𝟙 _) : IsPushout t t a b := by
  let : IsProper q := h.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  let : IsReduced (projectiveLine K) := WP.Geometry.ProjectiveLineGeometry.projectiveLine_reduced K
  obtain ⟨e, he⟩ := otherIso P b hb
  let j := otherComponentsι P.left.val
  let Y := pullback a j
  let f := pullback.fst a j
  let g := pullback.snd a j
  let : IsReduced Y := actualNodal_closedComponentIntersection_isReduced q h.nodal
    P.left.val P.left.property a ha
  let k := pullback.lift t (t ≫ e.hom)
    (show t ≫ a = (t ≫ e.hom) ≫ j by rw [Category.assoc, show e.hom ≫ j = b from he, ht])
  have hk : k ≫ f = t := pullback.lift_fst _ _ _
  have hk' : k ≫ g = t ≫ e.hom := pullback.lift_snd _ _ _
  have hpt (z : Y) : (f ≫ a) z = P.node := by
    apply P.only
    refine ⟨P.left, P.right, P.ne, ?_, ?_⟩
    · exact ha.le (Set.mem_range_self (f z))
    rw [show f ≫ a = g ≫ j from pullback.condition,
      ← (range_otherComponentsι P.left.val).trans P.other]
    exact Set.mem_range_self (g z)
  let : IsClosedImmersion k := isClosedImmersion_of_comp_eq_id (f ≫ a ≫ q) _
    (by rw [← Category.assoc, hk, hg])
  let : Surjective k := ⟨fun z => ⟨groundPoint K, (f ≫ a).injective
    ((hpt _).trans (hpt z).symm)⟩⟩
  let : IsIso k := isIso_of_isClosedImmersion_of_surjective _
  apply (closedComponent_isPushout_with_otherComponents P.left.val a ha).of_iso
    (asIso k).symm (Iso.refl _) e.symm (Iso.refl _)
  · apply (cancel_epi k).mp
    rw [Iso.refl_hom, Category.comp_id, ← Category.assoc, hk]
    exact (IsIso.hom_inv_id_assoc k t).symm
  · apply (cancel_epi k).mp
    change k ≫ g ≫ e.inv = k ≫ inv k ≫ t
    rw [← Category.assoc, hk', Category.assoc, e.hom_inv_id, Category.comp_id,
      IsIso.hom_inv_id_assoc]
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
  rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← he, e.inv_hom_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves.RationalTree
