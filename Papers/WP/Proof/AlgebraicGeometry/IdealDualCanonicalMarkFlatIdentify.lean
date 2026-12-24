import Papers.WP.Proof.AlgebraicGeometry.IdealDualCanonicalMarkFlatQuotient

/-! Cartesian restriction of one canonical marked Proj using its literal identified ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    (I : Ideal R) [Module.FinitePresentation R I] (J : Ideal S)
    (hJ : I.map (algebraMap R S) = J)

/-- The actual Cartesian Proj restriction, with the explicitly identified
target ideal used for its source projectivization. -/
def idealDualFlatProjRestrictionOfEq :
    intrinsicSymmetricProj S (Module.Dual S J) ⟶
      intrinsicSymmetricProj R (Module.Dual R I) := by
  subst J
  exact idealDualFlatProjRestriction I

/-- A chosen trivialization extends to the same actual common quotient ideal. -/
def idealDualCanonicalLineFlatOfEq
    (e : IdealDualCoefficientCokernel I ≃ₗ[R ⧸ I] R ⧸ I) :
    IdealDualCoefficientCokernel J ≃ₗ[S ⧸ J] S ⧸ J := by
  subst J
  exact idealDualCanonicalLineFlat I S e

/-- The identified restriction retains its literal common affine ground. -/
theorem idealDualFlatProjRestrictionOfEq_isPullback :
    IsPullback (idealDualFlatProjRestrictionOfEq I J hJ)
      (intrinsicSymmetricProj_toBase S (Module.Dual S J))
      (intrinsicSymmetricProj_toBase R (Module.Dual R I))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  subst J
  exact idealDualFlatProjRestriction_isPullback I

variable {B : Type} [CommRing B] (δ : S →+* B) (hδ : J ≤ RingHom.ker δ)

/-- On an actual common affine chart, the chosen trivialization gives the
same canonical mark as its flat Proj restriction. -/
theorem idealDualCanonicalMark_flatRestrictionOfEq
    (e : IdealDualCoefficientCokernel I ≃ₗ[R ⧸ I] R ⧸ I)
    (e' : IdealDualCoefficientCokernel J ≃ₗ[S ⧸ J] S ⧸ J) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift J δ hδ)) ≫ idealDualCanonicalMark J e') ≫
      idealDualFlatProjRestrictionOfEq I J hJ =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I (δ.comp (algebraMap R S))
      (fun _ hr => hδ (hJ ▸ Ideal.mem_map_of_mem _ hr)))) ≫ idealDualCanonicalMark I e := by
  subst J
  rw [Category.assoc, idealDualFlatProjRestrictionOfEq,
    idealDualCanonicalMark_flatNaturality I e e', ← Category.assoc, ← Spec.map_comp]
  apply congrArg (fun g => g ≫ idealDualCanonicalMark I e)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  rfl

end WP.AlgebraicGeometry
