import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLocalChangedComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSmoothTransport

/-! An isomorphism of canonical images carrying the retained point lifts
to the original one-marked stable families over any local Noetherian complex base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R]
    {g : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (D : ActualStableCanonicalFiniteFramesArbitraryBase F) (h : 2 < 2 * g)

private abbrev p := F.prestable.projection
private abbrev O (l : Fin D.size) : F.prestable.curve.Opens := (D.opens l).val
private abbrev u (l j : Fin D.size) : Γ(F.prestable.curve, O F D l ⊓ O F D j) :=
  actualOpenFrameTransition (O F D) D.frame l j
private abbrev a := actualAffineSectionProj_generatedMap (O F D) (u F D) (p F)
  (fun l j => (actualOpenFrameTransition (O F D) D.frame l j).isUnit)
private abbrev q := (a F D).imageι ≫ gradedProjToCoefficients
  (actualAffineSectionRing_grade (p F) (O F D) (u F D))
private abbrev d := actualForgetOnlyMarkCanonical_globalImageMap F
  (O F D) D.frame D.covers (fun l => (D.opens l).property) h

private theorem image_over : d F D h ≫ q F D = p F :=
  (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F
    (O F D) D.frame D.covers (fun l => (D.opens l).property) h).2.2.2.1

private abbrev σ := F.prestable.marks 0

private theorem retained_over : (σ F ≫ d F D h) ≫ q F D = 𝟙 _ := by
  rw [Category.assoc, image_over]
  exact F.prestable.section_eq 0

private theorem retained_closed : IsClosedImmersion (σ F ≫ d F D h) := by
  let _ : IsProper (q F D) := actualForgetOnlyMarkCanonicalAffine_proper F D h
  let _ : IsClosedImmersion ((σ F ≫ d F D h) ≫ q F D) := by
    rw [retained_over]
    infer_instance
  exact IsClosedImmersion.of_comp _ (q F D)


variable [IsLocalRing R]
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (E : ActualStableCanonicalFiniteFramesArbitraryBase G)
    (v : (a F D).image ≅ (a G E).image)
    (hq : v.hom ≫ q G E = q F D)
    (hm : (σ F ≫ d F D h) ≫ v.hom = σ G ≫ d G E h)

set_option maxRecDepth 6100 in
set_option maxHeartbeats 6000000 in
-- Transfer the unchanged case along the marked image before invoking the two projective lifts.
include hq hm in
/-- The actual retained comparison lifts on the original one-pointed families,
without a separate hypothesis on either geometric closed contraction. -/
theorem actualForgetOnlyMarkCanonical_localComparison :
    ∃ e : F ⟶ G, e.iso.hom ≫ d G E h = d F D h ≫ v.hom := by
  have hv : v.inv ≫ q F D = q G E := by rw [← hq,Iso.inv_hom_id_assoc]
  have hm' : (σ G ≫ d G E h) ≫ v.inv = σ F ≫ d F D h := by
    rw [← hm,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hi : IsIso (d F D h) ↔ IsIso (d G E h) := by
    constructor
    · intro he
      refine actualForgetOnlyMarkCanonical_isIso_of_marked_image G E h F
        (v.symm ≪≫ (asIso (d F D h)).symm) ?_ ?_
      · change (v.inv ≫ inv (d F D h)) ≫ p F = _
        have he' : inv (d F D h) ≫ p F = q F D := by
          apply (cancel_epi (d F D h)).mp
          rw [IsIso.hom_inv_id_assoc,image_over]
        rw [Category.assoc,he',hv]
      · change (σ G ≫ d G E h) ≫ v.inv ≫ inv (d F D h) = _
        rw [← Category.assoc,hm',Category.assoc,IsIso.hom_inv_id,Category.comp_id]
    · intro he
      refine actualForgetOnlyMarkCanonical_isIso_of_marked_image F D h G
        (v ≪≫ (asIso (d G E h)).symm) ?_ ?_
      · change (v.hom ≫ inv (d G E h)) ≫ p G = _
        have he' : inv (d G E h) ≫ p G = q G E := by
          apply (cancel_epi (d G E h)).mp
          rw [IsIso.hom_inv_id_assoc,image_over]
        rw [Category.assoc,he',hq]
      · change (σ F ≫ d F D h) ≫ v.hom ≫ inv (d G E h) = _
        rw [← Category.assoc,hm,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  have he : ∃ e : F.prestable.curve ≅ G.prestable.curve,
      e.hom ≫ d G E h = d F D h ≫ v.hom ∧ σ F ≫ e.hom = σ G := by
    by_cases ht : IsIso (d F D h)
    · let _ := hi.mp ht
      let e := asIso (d F D h) ≪≫ v ≪≫ (asIso (d G E h)).symm
      have he : e.hom ≫ d G E h = d F D h ≫ v.hom := by
        change (d F D h ≫ v.hom ≫ inv (d G E h)) ≫ d G E h = _
        rw [Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
      refine ⟨e,he,(cancel_mono (d G E h)).mp ?_⟩
      rw [Category.assoc,he,← Category.assoc,hm]
    · exact actualForgetOnlyMarkCanonical_localChangedComparison F D h G E v hq hm ht
        (fun h' => ht (hi.mpr h'))
  obtain ⟨e,he,hs⟩ := he
  have hg : e.hom ≫ p G = p F := by
    rw [← image_over G E h,← Category.assoc,he,Category.assoc,hq,image_over]
  exact ⟨⟨e,hg,fun i => by rw [Subsingleton.elim i 0]; exact hs⟩,he⟩

end WP.AlgebraicGeometry.MarkedCurves
