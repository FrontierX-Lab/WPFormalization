import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLiftGeometricFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLiftIsomorphism

/-! Reconstruction of the one-marked stable family from its canonical
image and the retained point in the nontrivial special-fibre case. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra ℂ R]
    [Field K] [IsAlgClosed K] {g : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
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

omit [IsLocalRing R] in
private theorem image_over : d F D h ≫ q F D = p F :=
  (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F
    (O F D) D.frame D.covers (fun l => (D.opens l).property) h).2.2.2.1

variable [Algebra ℂ K] [CharZero K] [Algebra R K]
private abbrev t := Spec.algebraMap R K
private abbrev G := cartesianStableFamily F (t (R := R) (K := K))


private abbrev σ := F.prestable.marks 0

omit [IsLocalRing R] in
private theorem retained_over : (σ F ≫ d F D h) ≫ q F D = 𝟙 _ := by
  rw [Category.assoc, image_over]
  exact F.prestable.section_eq 0

omit [IsLocalRing R] in
private theorem retained_closed : IsClosedImmersion (σ F ≫ d F D h) := by
  let _ : IsProper (q F D) := actualForgetOnlyMarkCanonicalAffine_proper F D h
  let _ : IsClosedImmersion ((σ F ≫ d F D h) ≫ q F D) := by
    rw [retained_over]
    infer_instance
  exact IsClosedImmersion.of_comp _ (q F D)

set_option maxRecDepth 5700 in
set_option maxHeartbeats 4500000 in
-- Apply the geometric finiteness argument and the actual sheaf quotient to the same comparison.
omit [IsLocalRing R] in
/-- For an arbitrary affine Noetherian complex base every actual lift to the
ideal dual model of the canonical image is an isomorphism. -/
theorem actualForgetOnlyMarkCanonical_lift_isIso
    [IsLocallyNoetherian (a F D).image] [IsSeparated (terminal.from (a F D).image)]
    [IsClosedImmersion (σ F)] [IsClosedImmersion (σ F ≫ d F D h)]
    (L : ActualMarkedIdealDualLift (σ F) (d F D h)) : IsIso L.hom := by
  let _ : IsFinite L.hom := actualForgetOnlyMarkCanonical_lift_isFinite F D h L
  let _ : IsProper (p F) := F.prestable.proper
  let _ : F.prestable.curve.IsSeparated := ⟨by rw [← terminal.comp_from (p F)]; infer_instance⟩
  exact L.isIso_of_finite (actualForgetOnlyMarkCanonical_globalImageMap_isSheafQuotient
    F (O F D) D.frame D.covers (fun l => (D.opens l).property) h).2

set_option maxRecDepth 6100 in
set_option maxHeartbeats 5900000 in
-- Keep both the contraction equation and the marking equation for every permitted trivialization.
/-- Over a local Noetherian complex base, when the closed geometric fibre
contracts a component, the original marked family is the relative symmetric
Proj of the actual retained ideal dual, over its canonical image. -/
theorem actualForgetOnlyMarkCanonical_localIdealDualIso
    (hK : ∀ r : R, ¬ IsUnit r → algebraMap R K r = 0)
    (D' : ActualStableCanonicalFiniteFramesArbitraryBase (G F (K := K)))
    (hn : ¬ IsIso (d (G F (K := K)) D' h)) :
    letI : IsProper (q F D) := actualForgetOnlyMarkCanonicalAffine_proper F D h
    letI : IsLocallyNoetherian (a F D).image := LocallyOfFiniteType.isLocallyNoetherian (q F D)
    letI : IsSeparated (terminal.from (a F D).image) := by
      rw [← terminal.comp_from (q F D)]
      infer_instance
    letI : IsClosedImmersion (σ F) := stableMarked_section_isClosedImmersion F 0
    letI := retained_closed F D h
    ∃ e : F.prestable.curve ≅ actualIdealDualRelativeProj (σ F ≫ d F D h).ker,
      e.hom ≫ actualIdealDualRelativeProj_toBase (σ F ≫ d F D h).ker = d F D h ∧
      ∀ (M : Type) (U : M → (a F D).image.affineOpens)
        (hU : ∀ x : Spec (CommRingCat.of R), ∃ i, (σ F ≫ d F D h) x ∈ (U i).val)
        (E : ∀ i, let A := Γ((a F D).image, (U i).val)
          let J := (σ F ≫ d F D h).ker.ideal (U i)
          IdealDualCoefficientCokernel J ≃ₗ[A ⧸ J] A ⧸ J),
        σ F ≫ e.hom = actualClosedMarkGlobalLift (σ F ≫ d F D h) U hU E := by
  let _ : IsProper (q F D) := actualForgetOnlyMarkCanonicalAffine_proper F D h
  let _ : IsLocallyNoetherian (a F D).image := LocallyOfFiniteType.isLocallyNoetherian (q F D)
  let _ : IsSeparated (terminal.from (a F D).image) := by
    rw [← terminal.comp_from (q F D)]
    infer_instance
  let _ : IsClosedImmersion (σ F) := stableMarked_section_isClosedImmersion F 0
  let _ := retained_closed F D h
  obtain ⟨L⟩ := actualForgetOnlyMarkCanonical_localIdealDualLift F D h hK D' hn
  let _ := actualForgetOnlyMarkCanonical_lift_isIso F D h L
  exact ⟨asIso L.hom,L.contracts,fun M U hU E => L.marked U hU E⟩

end WP.AlgebraicGeometry.MarkedCurves
