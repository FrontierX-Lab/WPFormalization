import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-! A finite collection of the actual overlap maps and compatibility
equations descends to a single stage of an affine-transition limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I J : Type} [Category.{0} I] [IsCofiltered I] [Finite J]
variable {S : Scheme.{0}} (D : J → I ⥤ Scheme.{0})
variable (t : ∀ j, D j ⟶ (Functor.const I).obj S)
variable (c : ∀ j, Cone (D j)) (hc : ∀ j, IsLimit (c j))
variable [∀ (j : J) {i i' : I} (v : i ⟶ i'), IsAffineHom ((D j).map v)]

include hc

/-- A finite list of maps from actual affine-transition limits to
finitely presented schemes descends to one common stage. -/
theorem exists_finiteMorphisms_descend_on_affineTransitionLimit
    [∀ (j : J) (i : I), CompactSpace ↥((D j).obj i)]
    [∀ (j : J) (i : I), QuasiSeparatedSpace ((D j).obj i)]
    (X : J → Scheme.{0}) (q : ∀ j, X j ⟶ S)
    [∀ j, LocallyOfFinitePresentation (q j)] (a : ∀ j, (c j).pt ⟶ X j)
    (ha : ∀ j, (c j).π ≫ t j = (Functor.const I).map (a j ≫ q j)) :
    ∃ i : I, ∃ b : ∀ j, (D j).obj i ⟶ X j,
      ∀ j, (c j).π.app i ≫ b j = a j ∧ b j ≫ q j = (t j).app i := by
  classical
  let := Fintype.ofFinite J
  choose i g hg using fun j =>
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation (D j) (t j) (q j)
      (c j) (hc j) (a j) (ha j)
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image i)
  let u (j : J) : k ⟶ i j :=
    (hk (Finset.mem_image_of_mem _ (Finset.mem_univ j))).some
  refine ⟨k, fun j => (D j).map (u j) ≫ g j, fun j => ⟨?_, ?_⟩⟩
  · rw [← Category.assoc, (c j).w (u j), (hg j).1]
  · rw [Category.assoc, (hg j).2]
    simpa only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] using
      (t j).naturality (u j)

/-- If finitely many pairs of maps agree on the actual limits, all their
equalities already hold after the same finite-stage transition. -/
theorem exists_finiteMorphismEqualities_descend_on_affineTransitionLimit
    [∀ (j : J) (i : I), CompactSpace ↥((D j).obj i)]
    (i : I) (X : J → Scheme.{0}) (q : ∀ j, X j ⟶ S)
    [∀ j, LocallyOfFiniteType (q j)] (a b : ∀ j, (D j).obj i ⟶ X j)
    (ha : ∀ j, (t j).app i = a j ≫ q j) (hb : ∀ j, (t j).app i = b j ≫ q j)
    (hab : ∀ j, (c j).π.app i ≫ a j = (c j).π.app i ≫ b j) :
    ∃ k : I, ∃ u : k ⟶ i, ∀ j, (D j).map u ≫ a j = (D j).map u ≫ b j := by
  classical
  choose k u hu using fun j =>
    Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType (D j) (t j) (q j)
      (c j) (hc j) (a j) (b j) (ha j) (hb j) (hab j)
  obtain ⟨k', u', v, hv⟩ := IsCofiltered.wideCospan u
  refine ⟨k', u', fun j => ?_⟩
  rw [← hv j, Functor.map_comp, Category.assoc, Category.assoc, hu j]

/-- A finite list of equalities of compact overlap opens on actual limits
holds after a common finite-stage transition. -/
theorem exists_finiteCompactOpenEqualities_descend_on_affineTransitionLimit
    (i : I) (U V : ∀ j, ((D j).obj i).Opens)
    (hU : ∀ j, IsCompact (U j : Set ((D j).obj i)))
    (hV : ∀ j, IsCompact (V j : Set ((D j).obj i)))
    (H : ∀ j, (c j).π.app i ⁻¹ᵁ U j = (c j).π.app i ⁻¹ᵁ V j) :
    ∃ k : I, ∃ u : k ⟶ i, ∀ j, (D j).map u ⁻¹ᵁ U j = (D j).map u ⁻¹ᵁ V j := by
  classical
  choose k u hu using fun j =>
    exists_map_preimage_eq_map_preimage (D j) (c j) (hc j) (hU j) (hV j) (H j)
  obtain ⟨k', u', v, hv⟩ := IsCofiltered.wideCospan u
  refine ⟨k', u', fun j => ?_⟩
  rw [← hv j, Functor.map_comp, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, hu j]

/-- A finite collection of actual compact opens descends to compact opens
over one common stage of their respective affine-transition diagrams. -/
theorem exists_finiteCompactOpens_descend_on_affineTransitionLimit
    (U : ∀ j, (c j).pt.Opens) (hU : ∀ j, IsCompact (U j : Set (c j).pt)) :
    ∃ i : I, ∃ V : ∀ j, ((D j).obj i).Opens,
      ∀ j, IsCompact (V j : Set ((D j).obj i)) ∧ (c j).π.app i ⁻¹ᵁ V j = U j := by
  classical
  let := Fintype.ofFinite J
  choose i V hV using fun j => exists_preimage_eq (D j) (c j) (hc j) (U j) (hU j)
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image i)
  let u (j : J) : k ⟶ i j :=
    (hk (Finset.mem_image_of_mem _ (Finset.mem_univ j))).some
  refine ⟨k, fun j => (D j).map (u j) ⁻¹ᵁ V j, fun j => ⟨?_, ?_⟩⟩
  · exact QuasiCompact.isCompact_preimage (f := (D j).map (u j)) _ (V j).isOpen (hV j).1
  · rw [← Scheme.Hom.comp_preimage, (c j).w (u j), (hV j).2]

end WP.AlgebraicGeometry.MarkedCurves
