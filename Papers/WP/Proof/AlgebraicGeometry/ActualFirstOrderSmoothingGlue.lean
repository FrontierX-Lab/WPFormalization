import Papers.WP.Proof.AlgebraicGeometry.ActualFirstOrderSmoothingChart

/-! Gluing flat lifts while retaining the actual lifted affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice.ArtinGlue

variable {Z X Y T S W : Scheme.{0}} {U V : Z.Opens}

theorem glue_flat_charts (hcov : U ⊔ V = ⊤) {q : Z ⟶ T} {u : T ⟶ S}
    {p : X ⟶ S} {r : Y ⟶ S} [Flat p] [Flat r] [LocallyOfFiniteType p] [LocallyOfFiniteType r]
    {a : U.toScheme ⟶ X} {b : V.toScheme ⟶ Y}
    (ha : IsPullback a (U.ι ≫ q) p u) (hb : IsPullback b (V.ι ≫ q) r u)
    (l : W ⟶ X) (m : W ⟶ Y) [IsOpenImmersion l] [IsOpenImmersion m]
    (e : l ≫ p = m ≫ r)
    (hl : a ⁻¹ᵁ l.opensRange = U.ι ⁻¹ᵁ V) (hm : b ⁻¹ᵁ m.opensRange = V.ι ⁻¹ᵁ U)
    (c : (U ⊓ V : Z.Opens).toScheme ⟶ W)
    (h₁ : c ≫ l = Z.homOfLE (show U ⊓ V ≤ U from inf_le_left) ≫ a)
    (h₂ : c ≫ m = Z.homOfLE (show U ⊓ V ≤ V from inf_le_right) ≫ b) :
    ∃ (P : Scheme.{0}) (p' : P ⟶ S) (f : Z ⟶ P),
      Flat p' ∧ LocallyOfFiniteType p' ∧ IsPullback f q p' u ∧
      (∃ w : X ⟶ P, IsOpenImmersion w ∧ w ≫ p' = p ∧ U.ι ≫ f = a ≫ w) ∧
      (∃ w : Y ⟶ P, IsOpenImmersion w ∧ w ≫ p' = r ∧ V.ι ≫ f = b ≫ w) := by
  let P := pushout l m
  let d := pushout.desc p r e
  let i := pushout.inl l m
  let k := pushout.inr l m
  let C := pushoutTwoChartCover l m
  have hi : i ≫ d = p := pushout.inl_desc _ _ _
  have hk : k ≫ d = r := pushout.inr_desc _ _ _
  have hcompat : Z.homOfLE (show U ⊓ V ≤ U from inf_le_left) ≫ a ≫ i =
      Z.homOfLE (show U ⊓ V ≤ V from inf_le_right) ≫ b ≫ k := by
    rw [← Category.assoc, ← Category.assoc, ← h₁, ← h₂, Category.assoc, Category.assoc]
    exact congrArg (c ≫ ·) pushout.condition
  obtain ⟨f, hf, hg⟩ := glue hcov _ _ hcompat
  have he : f ≫ d = q ≫ u := by
    apply hom_ext hcov
    · rw [← Category.assoc, hf, Category.assoc, hi, ha.w, Category.assoc]
    rw [← Category.assoc, hg, Category.assoc, hk, hb.w, Category.assoc]
  refine ⟨P, d, f, ?_, ?_, ?_, ⟨i,inferInstance,hi,hf⟩, ⟨k,inferInstance,hk,hg⟩⟩
  · apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) C).mpr
    intro t
    change Bool at t
    cases t
    · change Flat (i ≫ d)
      rw [hi]
      infer_instance
    change Flat (k ≫ d)
    rw [hk]
    infer_instance
  · apply (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) C).mpr
    intro t
    change Bool at t
    cases t
    · change LocallyOfFiniteType (i ≫ d)
      rw [hi]
      infer_instance
    change LocallyOfFiniteType (k ≫ d)
    rw [hk]
    infer_instance
  apply isPullback_of_openCover_upperRight ⟨he⟩ C
  intro t
  change Bool at t
  cases t
  · apply restrict_square (chart_pullback hcov hf hg (by
      rw [show k ⁻¹ᵁ i.opensRange = m.opensRange from pushoutRight_preimage_left l m, hm]))
    rw [hi]
    exact ha
  apply restrict_square (chart_pullback ((sup_comm _ _).trans hcov) hg hf (by
    rw [show i ⁻¹ᵁ k.opensRange = l.opensRange from pushoutLeft_preimage_right l m, hl]))
  rw [hk]
  exact hb

section

variable {Z X Y W : Scheme.{0}} {A : Type} [CommRing A] [IsLocalRing A]
    {e : A} (he : e ≠ 0) (hs : e * e = 0)
    (hm : ∀ m ∈ IsLocalRing.maximalIdeal A, m * e = 0)

local notation "I" => Ideal.span (singleton e : Set A)
local notation "j" => sp (Ideal.Quotient.mk (I))
local notation "B" => Spec (CommRingCat.of (A ⧸ (I)))
local notation "D" => Spec (CommRingCat.of A)

variable [IsArtinianRing A] {U V : Z.Opens}

include he hs hm in
theorem glue_overlap_charts [IsAffine X] [IsAffine Y]
    [IsAffine (U ⊓ V : Z.Opens).toScheme]
    (hcov : U ⊔ V = ⊤) {q : Z ⟶ B} {p : X ⟶ D} {r : Y ⟶ D}
    [Flat p] [Flat r] [LocallyOfFiniteType p] [LocallyOfFiniteType r]
    [Smooth ((U ⊓ V : Z.Opens).ι ≫ q)]
    {a : U.toScheme ⟶ X} {b : V.toScheme ⟶ Y}
    (ha : IsPullback a (U.ι ≫ q) p j) (hb : IsPullback b (V.ι ≫ q) r j) :
    ∃ (P : Scheme.{0}) (p' : P ⟶ D) (f : Z ⟶ P),
      Flat p' ∧ LocallyOfFiniteType p' ∧ IsPullback f q p' j ∧
      (∃ w : X ⟶ P, IsOpenImmersion w ∧ w ≫ p' = p ∧ U.ι ≫ f = a ≫ w) ∧
      (∃ w : Y ⟶ P, IsOpenImmersion w ∧ w ≫ p' = r ∧ V.ι ≫ f = b ≫ w) := by
  let l := Z.homOfLE (show U ⊓ V ≤ U from inf_le_left)
  let m := Z.homOfLE (show U ⊓ V ≤ V from inf_le_right)
  obtain ⟨L, c, hL, hc, hc', hc''⟩ := restrict_lift he hs hm ha l
  obtain ⟨M, d, hM, hd, hd', hd''⟩ := restrict_lift he hs hm hb m
  have hl : l ≫ U.ι = (U ⊓ V : Z.Opens).ι := Z.homOfLE_ι _
  have hm' : m ≫ V.ι = (U ⊓ V : Z.Opens).ι := Z.homOfLE_ι _
  rw [← Category.assoc, hl] at hc
  rw [← Category.assoc, hm'] at hd
  obtain ⟨f, hf, hf'⟩ := iso hs hc hd
  refine glue_flat_charts hcov ha hb L.ι (f.hom ≫ M.ι)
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

end

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice.ArtinGlue
