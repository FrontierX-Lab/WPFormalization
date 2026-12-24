import Papers.WP.Proof.AlgebraicGeometry.ActualStableArtinGlueMap

/-! Gluing flat lifts of a curve on a pair of affine opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice.ArtinGlue

variable {Z X Y W : Scheme.{0}} {A : Type} [CommRing A] [IsLocalRing A]
    {e : A} (he : e ≠ 0) (hs : e * e = 0)
    (hm : ∀ m ∈ IsLocalRing.maximalIdeal A, m * e = 0)

local notation "I" => Ideal.span (singleton e : Set A)
local notation "j" => sp (Ideal.Quotient.mk (I))
local notation "B" => Spec (CommRingCat.of (A ⧸ (I)))
local notation "D" => Spec (CommRingCat.of A)

include he hs hm in
theorem restrict_lift [IsAffine X] [IsAffine W] {a : Z ⟶ X} {q : Z ⟶ B} {p : X ⟶ D}
    [Flat p] [LocallyOfFiniteType p] (ha : IsPullback a q p j)
    (t : W ⟶ Z) [IsOpenImmersion t] :
    ∃ (L : X.Opens) (c : W ⟶ L.toScheme), IsAffine L.toScheme ∧
      IsPullback c (t ≫ q) (L.ι ≫ p) j ∧ a ⁻¹ᵁ L = t.opensRange ∧ c ≫ L.ι = t ≫ a := by
  let : IsClosedImmersion a :=
    MorphismProperty.of_isPullback ha.flip (SocleCover.cut_closed e)
  obtain ⟨U, hU, hu⟩ := a.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp
    t.opensRange.isOpen
  let L : X.Opens := ⟨U, hU⟩
  have hL : a ⁻¹ᵁ L = t.opensRange := SetLike.coe_injective hu
  have hA := SocleCover.affine_open_thickening he hs hm ha
    (show IsAffineOpen (a ⁻¹ᵁ L) by rw [hL]; exact isAffineOpen_opensRange t)
  have hsub : Set.range (t ≫ a) ⊆ Set.range L.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    change t w ∈ a ⁻¹ᵁ L
    rw [hL]
    exact ⟨w, rfl⟩
  let c := IsOpenImmersion.lift L.ι (t ≫ a) hsub
  have hc : c ≫ L.ι = t ≫ a := IsOpenImmersion.lift_fac _ _ _
  have hb := IsOpenImmersion.isPullback c t L.ι a hc.symm
    (by rw [Scheme.Opens.opensRange_ι, hL])
  exact ⟨L, c, hA, hb.paste_vert ha, hL, hc⟩

variable [IsArtinianRing A]

include hs in
theorem iso [IsAffine X] [IsAffine Y] [IsAffine Z] {a : Z ⟶ X} {b : Z ⟶ Y}
    {p : X ⟶ D} {r : Y ⟶ D} {q : Z ⟶ B}
    [Flat p] [Flat r] [LocallyOfFiniteType r] [Smooth q]
    (ha : IsPullback a q p j) (hb : IsPullback b q r j) :
    ∃ f : X ≅ Y, f.hom ≫ r = p ∧ a ≫ f.hom = b := by
  have hI : (I) ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, pow_two, hs]
  let : Smooth r := smooth_lift hI hb
  obtain ⟨f, hf, hf'⟩ := exists_map hI ha hb
  let : IsIso f := iso_lift hI ha hb f hf hf'
  exact ⟨asIso f, hf, hf'⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice.ArtinGlue
