import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLocalPoleGenerators
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalPoleRelativeLift

/-! The relative ideal-dual comparison for the actual canonical image of a
one-pointed stable family with contraction on its special geometric fibre. -/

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

set_option maxRecDepth 5250 in
set_option maxHeartbeats 6700000 in
-- Match the original canonical image, its actual section, and the primitive dual quotient.
/-- In the nontrivial special-fibre case there is a global marked morphism
from the original family to the relative Proj of the retained ideal dual.
The morphism lies over the contraction and has explicit pole coordinates. -/
theorem actualForgetOnlyMarkCanonical_localIdealDualLift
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
    Nonempty (ActualMarkedIdealDualLift (σ F) (d F D h)) := by
  let _ : IsProper (q F D) := actualForgetOnlyMarkCanonicalAffine_proper F D h
  let _ : IsLocallyNoetherian (a F D).image := LocallyOfFiniteType.isLocallyNoetherian (q F D)
  let _ : IsSeparated (terminal.from (a F D).image) := by
    rw [← terminal.comp_from (q F D)]
    infer_instance
  let _ : IsClosedImmersion (σ F) := stableMarked_section_isClosedImmersion F 0
  let _ := retained_closed F D h
  let _ : GeometricallyConnected (q F D) :=
    actualForgetOnlyMarkCanonical_localImage_geometricallyConnected F
      (O F D) D.frame D.covers (fun l => (D.opens l).property) h
  let _ : GeometricallyReduced (q F D) :=
    (actualForgetOnlyMarkCanonicalAffine_flatReduced F D h).2
  let _ : Flat (q F D) := (actualForgetOnlyMarkCanonicalAffine_flatReduced F D h).1
  obtain ⟨B,s,τ,e,hB,hu,_,h₁,h₂⟩ :=
    actualForgetOnlyMarkCanonical_localPoleGenerators F D h hK D' hn
  exact actualMarkedIdealDualLift_of_nodal (σ F) (d F D h) (q F D) (retained_over F D h)
    (actualForgetOnlyMarkCanonicalAffine_fieldNodal F D h) B hB s τ e hu h₁ h₂

end WP.AlgebraicGeometry.MarkedCurves
