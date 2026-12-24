import Mathlib.AlgebraicGeometry.Fiber

/-! An actual residue fibre of an affine-ground scheme is a Cartesian
residue fibre after localizing the original affine ground at the point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R))
  (z : Spec (CommRingCat.of R))

private abbrev A := Localization.AtPrime z.asIdeal
private abbrev K := z.asIdeal.ResidueField
private abbrev affineLoc : Spec (CommRingCat.of (A z)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (A z)))

private abbrev closedRes : Spec (CommRingCat.of (K z)) ⟶ Spec (CommRingCat.of (A z)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (A z) (K z)))

private abbrev residueIdentification : Spec ((Spec (CommRingCat.of R)).residueField z) ⟶
    Spec (CommRingCat.of (K z)) :=
  Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of R) z).inv

private theorem residueIdentification_comp :
    residueIdentification z ≫ closedRes z ≫ affineLoc z =
      (Spec (CommRingCat.of R)).fromSpecResidueField z := by
  have h : closedRes z ≫ affineLoc z =
      Spec.map (CommRingCat.ofHom (algebraMap R (K z))) := by
    rw [← Spec.map_comp]
    congr 1
  rw [h]
  exact Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField _ z

private abbrev pullbackStructuralMap := q.fiberToSpecResidueField z ≫ residueIdentification z

private theorem originalOuterSquare :
    IsPullback (q.fiberι z) (pullbackStructuralMap q z) q (closedRes z ≫ affineLoc z) := by
  have h := IsPullback.of_hasPullback q ((Spec (CommRingCat.of R)).fromSpecResidueField z)
  refine h.of_iso (Iso.refl _) (Iso.refl _) (asIso (residueIdentification z))
    (Iso.refl _) ?_ ?_ ?_ ?_
  · change q.fiberι z ≫ 𝟙 _ = 𝟙 _ ≫ q.fiberι z
    simp
  · change q.fiberToSpecResidueField z ≫ residueIdentification z = 𝟙 _ ≫ _
    rw [Category.id_comp]
  · simp
  · change (Spec (CommRingCat.of R)).fromSpecResidueField z ≫ 𝟙 _ =
      residueIdentification z ≫ closedRes z ≫ affineLoc z
    exact (Category.comp_id _).trans (residueIdentification_comp z).symm

/-- The actual original residue fibre maps to the original affine-prime
pullback, with the existing scheme structure on both source and target. -/
def actualAffineFibreToPrimeLocalization : q.fiber z ⟶ pullback q (affineLoc z) :=
  (IsPullback.of_hasPullback q (affineLoc z)).lift (q.fiberι z)
    (pullbackStructuralMap q z ≫ closedRes z)
    ((originalOuterSquare q z).w.trans (Category.assoc _ _ _).symm)

/-- The actual original fibre inclusion is the composite through the
canonical pullback to the local ring. -/
@[reassoc (attr := simp)]
theorem actualAffineFibreToPrimeLocalization_fst :
    actualAffineFibreToPrimeLocalization q z ≫ pullback.fst q (affineLoc z) = q.fiberι z :=
  (IsPullback.of_hasPullback q (affineLoc z)).lift_fst _ _ _

/-- The actual original fibre forms a Cartesian square over the residue
field of the original localized affine ground. -/
theorem actualAffineFibreToPrimeLocalization_isPullback :
    IsPullback (actualAffineFibreToPrimeLocalization q z) (pullbackStructuralMap q z)
      (pullback.snd q (affineLoc z)) (closedRes z) :=
  (originalOuterSquare q z).of_right' (IsPullback.of_hasPullback q (affineLoc z))

end WP.AlgebraicGeometry
