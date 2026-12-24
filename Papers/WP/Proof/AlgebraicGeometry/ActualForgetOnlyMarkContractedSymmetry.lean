import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkContractedSection

/-! Descent of marked arrows to the chosen point on the contracted family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (h : 2 < 2 * g) (y : T ⟶ S)
    (F G : StableMarkedCurveFamily S g 1)

private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h
private abbrev X := pullback F.prestable.projection y
private abbrev Y := pullback (q s h F) y
private abbrev C := actualForgetOnlyMarkPulledComparison s F h y
private abbrev p := pullback.snd (q s h F) y
private abbrev m :=
  cartesianMarks F.prestable.projection y F.prestable.marks F.prestable.section_eq 0

/-- The point on the contracted curve over the test scheme, possibly a node. -/
def actualForgetOnlyMarkPulledPoint : T ⟶ Y s h y F :=
  pullback.lift (y ≫ actualForgetOnlyMarkContractedSection s F h) (𝟙 T) (by
    rw [Category.assoc, actualForgetOnlyMarkContractedSection_over, Category.comp_id,
      Category.id_comp])

/-- An arrow descending a marked arrow preserves the chosen point, over any base change. -/
theorem actualForgetOnlyMarkPulledPoint_natural
    (a : X y F ⟶ X y G) (b : Y s h y F ⟶ Y s h y G)
    (ha : m y F ≫ a = m y G) (hb : C s h y F ≫ b = a ≫ C s h y G) :
    actualForgetOnlyMarkPulledPoint s h y F ≫ b =
      actualForgetOnlyMarkPulledPoint s h y G := by
  have ec (A : StableMarkedCurveFamily S g 1) :
      m y A ≫ C s h y A = actualForgetOnlyMarkPulledPoint s h y A :=
    actualForgetOnlyMarkContractedSection_pullback s A h y
  rw [← ec F, Category.assoc, hb, ← Category.assoc, ha, ec G]

variable [IsLocallyNoetherian T] [IsReduced T]

/-- Over reduced locally Noetherian tests the comparison detects equality of
morphisms to any separated scheme over the test base. -/
theorem actualForgetOnlyMarkPulledComparison_cancel {Z : Scheme.{0}} (r : Z ⟶ T)
    [IsSeparated r] {b b' : Y s h y F ⟶ Z} (hr : b ≫ r = b' ≫ r)
    (he : C s h y F ≫ b = C s h y F ≫ b') : b = b' := by
  obtain ⟨hFlat, hRed⟩ := actualForgetOnlyMarkCanonicalGlued_flatReduced s F h
  let _ : Flat (q s h F) := hFlat
  let _ : GeometricallyReduced (q s h F) := hRed
  let _ : Surjective (C s h y F) :=
    (actualForgetOnlyMarkPulledComparison_properSurjective s F h y).2
  exact ext_of_isDominant_of_isSeparated r hr (C s h y F) he

/-- If a marked isomorphism and its inverse both descend as morphisms over the
test base, their descents give a unique isomorphism with the required square.
The square also fixes the image of the marking, including at a node. -/
theorem actualForgetOnlyMarkPulledPoint_existsUnique_iso
    (a : X y F ≅ X y G) (ha : m y F ≫ a.hom = m y G)
    (b : Y s h y F ⟶ Y s h y G) (d : Y s h y G ⟶ Y s h y F)
    (hb : b ≫ p s h y G = p s h y F) (hd : d ≫ p s h y F = p s h y G)
    (h₁ : C s h y F ≫ b = a.hom ≫ C s h y G)
    (h₂ : C s h y G ≫ d = a.inv ≫ C s h y F) :
    ∃! e : Y s h y F ≅ Y s h y G, e.hom ≫ p s h y G = p s h y F ∧
      C s h y F ≫ e.hom = a.hom ≫ C s h y G ∧
      actualForgetOnlyMarkPulledPoint s h y F ≫ e.hom =
        actualForgetOnlyMarkPulledPoint s h y G := by
  have sep (A : StableMarkedCurveFamily S g 1) : IsSeparated (p s h y A) := by
    let _ : IsSeparated (q s h A) := actualForgetOnlyMarkCanonicalGlued_separated s A h
    infer_instance
  let _ : IsSeparated (p s h y F) := sep F
  let _ : IsSeparated (p s h y G) := sep G
  have bd : b ≫ d = 𝟙 _ := by
    apply actualForgetOnlyMarkPulledComparison_cancel s h y F (p s h y F)
    · rw [Category.assoc, hd, hb, Category.id_comp]
    · rw [← Category.assoc, h₁, Category.assoc, h₂, Iso.hom_inv_id_assoc, Category.comp_id]
  have db : d ≫ b = 𝟙 _ := by
    apply actualForgetOnlyMarkPulledComparison_cancel s h y G (p s h y G)
    · rw [Category.assoc, hb, hd, Category.id_comp]
    · rw [← Category.assoc, h₂, Category.assoc, h₁, Iso.inv_hom_id_assoc, Category.comp_id]
  refine ⟨⟨b, d, bd, db⟩, ⟨hb, h₁, ?_⟩, ?_⟩
  · exact actualForgetOnlyMarkPulledPoint_natural s h y F G a.hom b ha h₁
  · rintro e ⟨he, hc, _⟩
    apply Iso.ext
    exact actualForgetOnlyMarkPulledComparison_cancel s h y F (p s h y G)
      (he.trans hb.symm) (hc.trans h₁.symm)

end WP.AlgebraicGeometry.MarkedCurves
