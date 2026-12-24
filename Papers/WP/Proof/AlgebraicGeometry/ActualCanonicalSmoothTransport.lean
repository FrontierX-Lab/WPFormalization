import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLocalIdealDualIso
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkAffineSmoothSection
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalPreservesStableAffineFamily

/-! A marked identification of the canonical image with a stable one-pointed
family forces the contraction to be invertible. -/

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


omit [IsNoetherianRing R] in
private theorem smooth_test (K : Type) [Field K] [IsAlgClosed K]
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)) :
    actualSectionSmoothAtFieldTest (p F) (σ F) y := by
  intro w hw he
  let _ : Algebra R K := (Spec.preimage y).hom.toAlgebra
  let _ : CharZero K := charZero_of_injective_ringHom
    ((algebraMap R K).comp (algebraMap ℂ R)).injective
  let C := cartesianStableFamily F y
  let _ : IsProper (p C) := C.prestable.proper
  have hw' : w = σ C := by
    apply pullback.hom_ext
    · exact hw.trans (cartesianMarks_fst (p F) y F.prestable.marks F.prestable.section_eq 0).symm
    · exact he.trans (C.prestable.section_eq 0).symm
  rw [hw']
  let x := σ C (IsLocalRing.closedPoint K)
  let A : IrreducibleComponent C.prestable.curve :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  exact (actualStableFieldMark_lift_on_normalizedComponent C 0 A mem_irreducibleComponent).2

set_option maxRecDepth 6100 in
set_option maxHeartbeats 5200000 in
-- The smoothness tests pass along the Cartesian square over the identity base.
/-- An isomorphism carrying the retained mark to an actual stable mark
implies that no component was contracted anywhere on the original base. -/
theorem actualForgetOnlyMarkCanonical_isIso_of_marked_image
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (e : (a F D).image ≅ G.prestable.curve)
    (he : e.hom ≫ p G = q F D)
    (hm : (σ F ≫ d F D h) ≫ e.hom = σ G) : IsIso (d F D h) := by
  have H : IsPullback e.hom (q F D) (p G) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩
  apply actualForgetOnlyMarkCanonicalImage_isIso_of_unmarkedStableAffine F D h
  intro K _ _ y
  exact actualForgetOnlyMarkCanonicalAffineImage_finite_of_smoothSection F D h y
    (actualSectionSmoothAtFieldTest_cartesian H (hm.trans (Category.id_comp _).symm) y
      (smooth_test G K _))

end WP.AlgebraicGeometry.MarkedCurves
