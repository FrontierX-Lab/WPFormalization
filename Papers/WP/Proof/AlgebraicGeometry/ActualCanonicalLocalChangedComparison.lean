import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLocalClosedCase
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLiftsIdentification

/-! A comparison of retained curves lifts to a marked isomorphism in the
changed case over an arbitrary local Noetherian complex base. -/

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

set_option maxRecDepth 5800 in
set_option maxHeartbeats 5100000 in
-- Only one of the closed geometric extensions obtained from the nonisomorphism is needed.
private theorem lift
    [IsLocallyNoetherian (a F D).image] [IsSeparated (terminal.from (a F D).image)]
    [IsClosedImmersion (σ F)] [IsClosedImmersion (σ F ≫ d F D h)]
    (hn : ¬ IsIso (d F D h)) :
    Nonempty (ActualMarkedIdealDualLift (σ F) (d F D h)) := by
  apply actualForgetOnlyMarkCanonical_localClosedCase F D h hn
  intro K _ _ _ _ _ hK N hN
  exact actualForgetOnlyMarkCanonical_localIdealDualLift F D h hK N hN

set_option maxRecDepth 7100 in
set_option maxHeartbeats 9200000 in
-- Match all canonical frame choices on the two actual contracted curves.
include hq hm in
/-- In the noninvertible case the original retained isomorphism lifts,
with no extra condition on nilpotent directions or on the two pole choices. -/
theorem actualForgetOnlyMarkCanonical_localChangedComparison
    (hn : ¬ IsIso (d F D h)) (hn' : ¬ IsIso (d G E h)) :
    ∃ e : F.prestable.curve ≅ G.prestable.curve,
      e.hom ≫ d G E h = d F D h ≫ v.hom ∧ σ F ≫ e.hom = σ G := by
  let _ : IsProper (q F D) := actualForgetOnlyMarkCanonicalAffine_proper F D h
  let _ : IsProper (q G E) := actualForgetOnlyMarkCanonicalAffine_proper G E h
  let _ : IsLocallyNoetherian (a F D).image := LocallyOfFiniteType.isLocallyNoetherian (q F D)
  let _ : IsLocallyNoetherian (a G E).image := LocallyOfFiniteType.isLocallyNoetherian (q G E)
  let _ : IsSeparated (terminal.from (a F D).image) := by
    rw [← terminal.comp_from (q F D)]
    infer_instance
  let _ : IsSeparated (terminal.from (a G E).image) := by
    rw [← terminal.comp_from (q G E)]
    infer_instance
  let _ : IsClosedImmersion (σ F) := stableMarked_section_isClosedImmersion F 0
  let _ : IsClosedImmersion (σ G) := stableMarked_section_isClosedImmersion G 0
  let _ := retained_closed F D h
  let _ := retained_closed G E h
  obtain ⟨L⟩ := lift F D h hn
  obtain ⟨L'⟩ := lift G E h hn'
  let _ := actualForgetOnlyMarkCanonical_lift_isIso F D h L
  let _ := actualForgetOnlyMarkCanonical_lift_isIso G E h L'
  let _ : GeometricallyConnected (q F D) :=
    actualForgetOnlyMarkCanonical_localImage_geometricallyConnected F
      (O F D) D.frame D.covers (fun l => (D.opens l).property) h
  let _ : GeometricallyReduced (q F D) :=
    (actualForgetOnlyMarkCanonicalAffine_flatReduced F D h).2
  let _ : Flat (q F D) := (actualForgetOnlyMarkCanonicalAffine_flatReduced F D h).1
  have hr : Spec.algebraMap R R = 𝟙 _ := Spec.map_id _
  have H : IsPullback v.hom (q F D) (q G E) (Spec.algebraMap R R) := by
    rw [hr]
    exact IsPullback.of_horiz_isIso ⟨hq.trans (Category.comp_id _).symm⟩
  have hm' : (σ F ≫ d F D h) ≫ v.hom = Spec.algebraMap R R ≫ σ G ≫ d G E h := by
    rw [hr,Category.id_comp,hm]
  have hw : Nonempty (ActualMarkedDualGroundChange (σ G ≫ d G E h) (σ F ≫ d F D h)
      v.hom (Spec.algebraMap R R)) := by
    apply actualForgetOnlyMarkCanonical_localClosedCase G E h hn'
    intro K _ _ _ _ _ hK N hN
    exact actualForgetOnlyMarkCanonical_localIdealDualChange G E h H (σ F ≫ d F D h)
      (retained_over F D h) hm' (actualForgetOnlyMarkCanonicalAffine_fieldNodal F D h) hK N hN
  rw [hr] at hw
  obtain ⟨w⟩ := hw
  exact L.identification L' w

end WP.AlgebraicGeometry.MarkedCurves
