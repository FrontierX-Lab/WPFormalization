import Papers.WP.Proof.AlgebraicGeometry.ActualFlatSurjectiveSchematicDominance
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkContractedSection

/-! Cancellation of the original contraction over locally Noetherian test schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} [IsLocallyNoetherian S] [IsLocallyNoetherian T] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (h : 2 < 2 * g) (y : T ⟶ S)
    (F G : StableMarkedCurveFamily S g 1)

private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h
private abbrev X := pullback F.prestable.projection y
private abbrev Y := pullback (q s h F) y
private abbrev C := actualForgetOnlyMarkPulledComparison s F h y
private abbrev p := pullback.snd (q s h F) y

set_option maxHeartbeats 1700000 in
-- Typeclass search follows the two flat pullbacks of the original projections.
/-- The contraction remains an epimorphism after every locally Noetherian base
change. In particular, descents are unique on infinitesimal tests. -/
theorem actualForgetOnlyMarkPulledComparison_epi :
    Epi (C s h y F) := by
  obtain ⟨hFlat, hRed⟩ := actualForgetOnlyMarkCanonicalGlued_flatReduced s F h
  let _ : Flat (q s h F) := hFlat
  let _ : GeometricallyReduced (q s h F) := hRed
  let _ : Flat F.prestable.projection := F.prestable.flat
  let _ : Flat (C s h y F ≫ p s h y F) := by
    change Flat (actualForgetOnlyMarkPulledComparison s F h y ≫ pullback.snd _ _)
    rw [actualForgetOnlyMarkPulledComparison, pullback.lift_snd]
    infer_instance
  obtain ⟨hPr, hSur⟩ := actualForgetOnlyMarkPulledComparison_properSurjective s F h y
  let _ : IsProper (C s h y F) := hPr
  let _ : Surjective (C s h y F) := hSur
  let _ : IsSchemeTheoreticallyDominant (C s h y F) :=
    actualFlatSurjective_schematicDominance (C s h y F) (p s h y F)
  exact actualScheme_epi_of_surjective_of_app_injective (C s h y F)
    (C s h y F).surjective (C s h y F).app_injective

/-- If the two directions of a source isomorphism descend, their descents
are inverse isomorphisms over the base. No compatibility of the descended
arrows with the projections has to be imposed separately. -/
theorem actualForgetOnlyMarkPulledComparison_uniqueIso
    (a : X y F ≅ X y G)
    (ha : a.hom ≫ pullback.snd G.prestable.projection y = pullback.snd F.prestable.projection y)
    (b : Y s h y F ⟶ Y s h y G) (d : Y s h y G ⟶ Y s h y F)
    (h₁ : C s h y F ≫ b = a.hom ≫ C s h y G)
    (h₂ : C s h y G ≫ d = a.inv ≫ C s h y F) :
    ∃! e : Y s h y F ≅ Y s h y G, e.hom ≫ p s h y G = p s h y F ∧
      C s h y F ≫ e.hom = a.hom ≫ C s h y G := by
  let _ : Epi (C s h y F) := actualForgetOnlyMarkPulledComparison_epi s h y F
  let _ : Epi (C s h y G) := actualForgetOnlyMarkPulledComparison_epi s h y G
  have proj (A : StableMarkedCurveFamily S g 1) :
      C s h y A ≫ p s h y A = pullback.snd A.prestable.projection y :=
    pullback.lift_snd _ _ _
  have bd : b ≫ d = 𝟙 _ := by
    apply (cancel_epi (C s h y F)).mp
    rw [← Category.assoc, h₁, Category.assoc, h₂, Iso.hom_inv_id_assoc, Category.comp_id]
  have db : d ≫ b = 𝟙 _ := by
    apply (cancel_epi (C s h y G)).mp
    rw [← Category.assoc, h₂, Category.assoc, h₁, Iso.inv_hom_id_assoc, Category.comp_id]
  have hb : b ≫ p s h y G = p s h y F := by
    apply (cancel_epi (C s h y F)).mp
    rw [← Category.assoc, h₁, Category.assoc, proj, proj, ha]
  refine ⟨⟨b, d, bd, db⟩, ⟨hb, h₁⟩, ?_⟩
  intro e he
  apply Iso.ext
  exact (cancel_epi (C s h y F)).mp (he.2.trans h₁.symm)

end WP.AlgebraicGeometry.MarkedCurves
