import Papers.WP.Proof.AlgebraicGeometry.ActualProperResidueCoverWindow
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! One may pass from original isomorphism charts around every point of a proper
relative fibre to one whole open on its original base. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry

/-- A genuine restriction of a restriction that is an isomorphism remains an isomorphism. -/
theorem isIso_actualMorphismRestrict_of_le {X Y : Scheme.{0}} (f : X ⟶ Y)
    {U V : Y.Opens} (h : V ≤ U) (hIso : IsIso (f ∣_ U)) : IsIso (f ∣_ V) := by
  let : IsIso (f ∣_ U) := hIso
  have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr h]
  let a := morphismRestrictRestrict f U (U.ι ⁻¹ᵁ V) ≪≫ morphismRestrictEq f e
  exact (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _) a).mp inferInstance

/-- Original target restriction isomorphisms defined around all points of a proper relative
fibre extend over a single neighbourhood of the original base point. -/
theorem exists_isIso_near_actual_relativeFibre_of_targetOpens
    {X Y S : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ S) [IsProper g] (s : S)
    (h : ∀ y ∈ Set.range (g.fiberι s), ∃ U : Y.Opens, y ∈ U ∧ IsIso (f ∣_ U)) :
    ∃ V : S.Opens, s ∈ V ∧ IsIso (f ∣_ (g ⁻¹ᵁ V)) := by
  let ι := {U : Y.Opens // IsIso (f ∣_ U)}
  let U (i : ι) := i.1
  have hCover : Set.range (g.fiberι s) ⊆ (⨆ i, U i : Y.Opens) := by
    intro y hy
    obtain ⟨V,hyV,hV⟩ := h y hy
    exact Opens.mem_iSup.mpr ⟨⟨V,hV⟩,hyV⟩
  obtain ⟨V, hVs, hV⟩ := actualProper_residueFibre_open_neighbourhood g s _ hCover
  let W := g ⁻¹ᵁ V
  refine ⟨V, hVs, IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := .isomorphisms Scheme) (f := f ∣_ W) ?_⟩
  intro y
  have hy : W.ι y ∈ (⨆ i, U i : Y.Opens) := hV y.prop
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
  refine ⟨W.ι ⁻¹ᵁ U i, hi, ?_⟩
  apply (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
    (morphismRestrictRestrict f W (W.ι ⁻¹ᵁ U i))).mpr
  apply isIso_actualMorphismRestrict_of_le f _ i.2
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_le_right

end WP.AlgebraicGeometry
