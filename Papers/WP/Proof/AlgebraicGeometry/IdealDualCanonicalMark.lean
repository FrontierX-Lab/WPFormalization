import Papers.WP.Proof.AlgebraicGeometry.IdealDualCoefficientCokernel
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjQuotientSection
import Mathlib.Algebra.Module.LinearMap.End

/-! The canonical quotient marking line lives over the true closed marking
scheme, with its actual semilinear quotient map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] (I : Ideal R)

private abbrev D := Module.Dual R I
private abbrev Q := IdealDualCoefficientCokernel I

private def quotientAction : R ⧸ I →+* Module.End R (Q I) :=
  Ideal.Quotient.lift I (Module.toModuleEnd R (Q I)) (fun r hr =>
    LinearMap.ext fun x => idealDualCoefficientCokernel_smul_zero I ⟨r, hr⟩ x)

/-- The canonical quotient line is a module over the true coefficient ring
of the original marking. -/
instance idealDualCoefficientCokernel_quotientModule : Module (R ⧸ I) (Q I) :=
  Module.compHom (Q I) (quotientAction I)

theorem idealDualCoefficientCokernel_quotient_smul (r : R) (x : Q I) :
    Ideal.Quotient.mk I r • x = r • x :=
  rfl

/-- The actual quotient of the ideal dual is semilinear over restriction to
the original closed mark. -/
def idealDualCanonicalQuotient : D I →ₛₗ[Ideal.Quotient.mk I] Q I where
  toFun := (idealDualCoefficientInclusion I).range.mkQ
  map_add' := map_add _
  map_smul' r x := by
    rw [idealDualCoefficientCokernel_quotient_smul, LinearMap.map_smulₛₗ, RingHom.id_apply]

theorem idealDualCanonicalQuotient_surjective : Function.Surjective (idealDualCanonicalQuotient I) :=
  (idealDualCoefficientInclusion I).range.mkQ_surjective

/-- Whenever the canonical quotient is a line on the original closed mark,
it selects the corresponding morphism into the actual projectivization. -/
def idealDualCanonicalMark (e : Q I ≃ₗ[R ⧸ I] R ⧸ I) :
    Spec (CommRingCat.of (R ⧸ I)) ⟶ intrinsicSymmetricProj R (D I) :=
  intrinsicSymmetricProjQuotientSection (Ideal.Quotient.mk I) (idealDualCanonicalQuotient I)
    (idealDualCanonicalQuotient_surjective I) e

theorem idealDualCanonicalMark_over (e : Q I ≃ₗ[R ⧸ I] R ⧸ I) :
    idealDualCanonicalMark I e ≫ intrinsicSymmetricProj_toBase R (D I) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) :=
  intrinsicSymmetricProjQuotientSection_over _ _ _ _

theorem idealDualCanonicalMark_independent (e e' : Q I ≃ₗ[R ⧸ I] R ⧸ I) :
    idealDualCanonicalMark I e = idealDualCanonicalMark I e' :=
  intrinsicSymmetricProjQuotientSection_independent _ _ _ _ _

end WP.AlgebraicGeometry
