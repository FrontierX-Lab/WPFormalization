import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkImageSectionSmoothTests
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkRelativeSmoothImage
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalAffineProper
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalImageFlatMarkedRestriction

/-! Test the section on the actual scheme-theoretic image over a local base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (D : ActualStableCanonicalFiniteFramesArbitraryBase F)

private abbrev O (i : Fin D.size) := (D.opens i).val
private abbrev u (i j : Fin D.size) := (actualOpenFrameTransition (O F D) D.frame i j).val
private abbrev q := F.prestable.projection
private abbrev hu (i j : Fin D.size) := (actualOpenFrameTransition (O F D) D.frame i j).isUnit
private abbrev a := actualAffineSectionProj_generatedMap (O F D) (u F D) (q F) (hu F D)
private abbrev b := gradedProjToCoefficients (actualAffineSectionRing_grade (q F) (O F D) (u F D))
private abbrev p := (a F D).imageι ≫ b F D

private abbrev c (h : 2 < 2 * g) := actualForgetOnlyMarkCanonical_globalImageMap F
  (O F D) D.frame D.covers (fun i => (D.opens i).property) h
private abbrev t (h : 2 < 2 * g) := actualForgetOnlyMarkCanonical_globalComparison F
  (O F D) D.frame D.covers (fun i => (D.opens i).property) h

set_option maxRecDepth 5400 in
set_option maxHeartbeats 6200000 in
-- The original image immersion is invertible by the actual positive section cover.
private theorem imageι_iso (h : 2 < 2 * g) : IsIso (a F D).imageι := by
  let _ : IsProper (q F) := F.prestable.proper
  let _ : F.prestable.curve.IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  have hAff (i : Fin D.size) : IsAffineOpen (O F D i) := (D.opens i).property
  have hTop (i : Fin D.size) : IsAffineOpen (⊤ ⊓ O F D i) := by
    rw [top_inf_eq]
    exact hAff i
  have hOverlap (i j : Fin D.size) : IsAffineOpen (⊤ ⊓ (O F D i ⊓ O F D j)) := by
    simpa only [top_inf_eq] using (hAff i).inf (hAff j)
  have hCover :=
    actualForgetOnlyMarkCanonical_generatedOpen_eq_top F (O F D) D.frame D.covers hAff h
  let f := actualZariskiLineSectionProj_generatedMap (O F D) (u F D) (hu F D)
  let e := actualAffineSectionRing_groundProjIso (q F) (O F D) (u F D)
  let _ : IsProper (a F D) :=
    (actualAffineSectionProj_generatedMap_proper_surjective (O F D) (u F D)
      hTop hOverlap (hu F D) (q F) hCover).1
  have hF : f = a F D ≫ e.hom := by
    change f = (f ≫ e.inv) ≫ e.hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let _ : QuasiCompact f := hF.symm ▸ (inferInstance : QuasiCompact (a F D ≫ e.hom))
  exact actualAffineSectionProj_generatedImage_isIso (O F D) (u F D) (hu F D) hTop hOverlap (q F)

set_option maxRecDepth 6100 in
set_option maxHeartbeats 6800000 in
-- Compare the same marked section on the two isomorphic targets over the identity.
/-- Smoothness on the fibre of the original scheme-theoretic image suffices.
The ground homomorphism of the geometric point need not be flat. -/
theorem actualForgetOnlyMarkCanonicalLocalImage_finite_of_smoothSection [IsLocalRing R]
    (h : 2 < 2 * g) {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (hs : actualSectionSmoothAtFieldTest (p F D) (F.prestable.marks 0 ≫ c F D h) y) :
    let r := pullback.snd (q F) y
    let z : Fin 0 → (Spec (CommRingCat.of K) ⟶ pullback (q F) y) := Fin.elim0
    Finite (MarkedFamilyIso r r z z) := by
  let i := (a F D).imageι
  let _ : IsIso i := imageι_iso F D h
  let _ : IsProper (p F D) := actualForgetOnlyMarkCanonicalAffine_proper F D h
  have he : inv i ≫ p F D = b F D := IsIso.inv_hom_id_assoc i (b F D)
  let _ : LocallyOfFiniteType (b F D) := by
    rw [← he]
    infer_instance
  have H : IsPullback (inv i) (b F D) (p F D) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩
  have hc : c F D h ≫ i = t F D h :=
    (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F
      (O F D) D.frame D.covers (fun j => (D.opens j).property) h).2.2.1
  have ht : (F.prestable.marks 0 ≫ t F D h) ≫ inv i = 𝟙 _ ≫ (F.prestable.marks 0 ≫ c F D h) := by
    rw [← hc, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  have hy := actualSectionSmoothAtFieldTest_cartesian H ht y (by rw [Category.comp_id]; exact hs)
  let _ : Algebra R K := (Spec.preimage y).hom.toAlgebra
  have hY : Spec.algebraMap R K = y := Spec.map_preimage y
  rw [← hY] at hy ⊢
  exact actualForgetOnlyMarkCanonicalSectionProj_finite_of_smoothMarkedImage F
    (O F D) D.frame K D.covers (fun j => (D.opens j).property) h hy

end WP.AlgebraicGeometry.MarkedCurves
