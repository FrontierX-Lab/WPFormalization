import Papers.WP.Proof.AlgebraicGeometry.ActualStableArtinGlueOverlap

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

variable [IsArtinianRing A] {U V : Z.Opens}

include he hs hm in
theorem glue_overlap [IsAffine X] [IsAffine Y] [IsAffine (U ⊓ V : Z.Opens).toScheme]
    (hcov : U ⊔ V = ⊤) {q : Z ⟶ B} {p : X ⟶ D} {r : Y ⟶ D}
    [Flat p] [Flat r] [LocallyOfFiniteType p] [LocallyOfFiniteType r]
    [Smooth ((U ⊓ V : Z.Opens).ι ≫ q)]
    {a : U.toScheme ⟶ X} {b : V.toScheme ⟶ Y}
    (ha : IsPullback a (U.ι ≫ q) p j) (hb : IsPullback b (V.ι ≫ q) r j) :
    ∃ (P : Scheme.{0}) (p' : P ⟶ D) (f : Z ⟶ P),
      Flat p' ∧ LocallyOfFiniteType p' ∧ IsPullback f q p' j := by
  let l := Z.homOfLE (show U ⊓ V ≤ U from inf_le_left)
  let m := Z.homOfLE (show U ⊓ V ≤ V from inf_le_right)
  obtain ⟨L, c, hL, hc, hc', hc''⟩ := restrict_lift he hs hm ha l
  obtain ⟨M, d, hM, hd, hd', hd''⟩ := restrict_lift he hs hm hb m
  have hl : l ≫ U.ι = (U ⊓ V : Z.Opens).ι := Z.homOfLE_ι _
  have hm' : m ≫ V.ι = (U ⊓ V : Z.Opens).ι := Z.homOfLE_ι _
  rw [← Category.assoc, hl] at hc
  rw [← Category.assoc, hm'] at hd
  obtain ⟨f, hf, hf'⟩ := iso hs hc hd
  refine glue_flat hcov ha hb L.ι (f.hom ≫ M.ι)
    (by rw [Category.assoc, hf]) ?_ ?_ c hc'' ?_
  · rw [Scheme.Opens.opensRange_ι, hc']
    ext w
    change (∃ t : (U ⊓ V : Z.Opens).toScheme, l t = w) ↔ _
    constructor
    · rintro ⟨t, rfl⟩
      change U.ι (l t) ∈ V
      rw [← Scheme.Hom.comp_apply, hl]
      exact t.property.2
    intro h
    refine ⟨⟨w.val, w.property, h⟩, U.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hl]
    rfl
  · have hh : (f.hom ≫ M.ι).opensRange = M := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact (f.hom z).property
      intro h
      exact ⟨f.inv ⟨y, h⟩, by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]; rfl⟩
    rw [hh, hd']
    ext w
    change (∃ t : (U ⊓ V : Z.Opens).toScheme, m t = w) ↔ _
    constructor
    · rintro ⟨t, rfl⟩
      change V.ι (m t) ∈ U
      rw [← Scheme.Hom.comp_apply, hm']
      exact t.property.1
    intro h
    refine ⟨⟨w.val, h, w.property⟩, V.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hm']
    rfl
  rw [← Category.assoc, hf', hd'']

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice.ArtinGlue
