import Papers.WP.Proof.AlgebraicGeometry.ActualStableArtinGlueCover

/-! Gluing flat lifts of a curve on a pair of affine opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice.ArtinGlue

variable {Z X Y T S W : Scheme.{0}} {U V : Z.Opens}

theorem glue_flat (hcov : U ⊔ V = ⊤) {q : Z ⟶ T} {u : T ⟶ S}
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
      Flat p' ∧ LocallyOfFiniteType p' ∧ IsPullback f q p' u := by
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
  refine ⟨P, d, f, ?_, ?_, ?_⟩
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

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice.ArtinGlue
