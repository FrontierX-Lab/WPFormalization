import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalImageFlatMarkedRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalRelativeComparison

/-! Over a local base the image and section Proj have the same field fibres. -/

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

set_option maxRecDepth 4800 in
set_option maxHeartbeats 6100000 in
-- The kernel immersion is the genuine isomorphism supplied by the original affine sections.
/-- Compare the actual contracted fibre over a Noetherian local base
with its source by the isomorphism of the image with the section Proj. -/
theorem actualForgetOnlyMarkCanonicalLocalImage_geometricComparison [IsLocalRing R]
    (h : 2 < 2 * g) (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)) :
    ActualUnmarkedFibreComparison (pullback.snd (q F) y) (pullback.snd (p F D) y) := by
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
  let _ : IsIso (a F D).imageι :=
    actualAffineSectionProj_generatedImage_isIso (O F D) (u F D) (hu F D) hTop hOverlap (q F)
  let j := pullback.snd (a F D).imageι (pullback.fst (b F D) y)
  let E := (asIso j).symm ≪≫ pullbackRightPullbackFstIso (b F D) y (a F D).imageι
  have hE : E.hom ≫ pullback.snd (p F D) y = pullback.snd (b F D) y := by
    change (inv j ≫ (pullbackRightPullbackFstIso (b F D) y (a F D).imageι).hom) ≫ _ = _
    rw [Category.assoc, pullbackRightPullbackFstIso_hom_snd, IsIso.inv_hom_id_assoc]
  intro U T _ _ _ _ r t' _ _ _ i' j' hi hj hr hU hT m' n' d d'
  refine actualForgetOnlyMarkCanonicalSectionProj_geometricFibre_comparison
    F (O F D) D.frame h D.covers hAff y
    r t' i' (E ≪≫ j') hi ?_ hr hU hT d d'
  change (E.hom ≫ j'.hom) ≫ t' = _
  rw [Category.assoc, hj]
  exact hE

end WP.AlgebraicGeometry.MarkedCurves
