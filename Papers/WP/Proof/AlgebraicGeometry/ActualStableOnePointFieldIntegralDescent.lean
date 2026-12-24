import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointFieldIntegral
import Mathlib.FieldTheory.AlgebraicClosure

/-! Descent of the actual marked genus-one curve's integrality from its geometric fibre. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The original stable one-pointed genus-one curve is integral over its actual
characteristic-zero ground field. -/
theorem actualStableOnePointField_isIntegral_overField {K : Type} [Field K] [CharZero K]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) 1 1) :
    IsIntegral F.prestable.curve := by
  let E := AlgebraicClosure K
  let : CharZero E := charZero_of_injective_ringHom (algebraMap K E).injective
  let q := F.prestable.projection
  let b := Spec.map (CommRingCat.ofHom (algebraMap K E))
  let G := cartesianStableFamily F b
  let u := pullback.fst q b
  let : IsProper q := F.prestable.proper
  let : Flat q := F.prestable.flat
  let : IsLocallyNoetherian F.prestable.curve := LocallyOfFiniteType.isLocallyNoetherian q
  let : GeometricallyReduced q := F.prestable.reduced
  let : IsReduced F.prestable.curve :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian q
  let : IsIntegral (pullback q b) := actualStableOnePointField_isIntegral G
  let : Surjective b :=
    ⟨fun x => ⟨IsLocalRing.closedPoint E, Subsingleton.elim _ x⟩⟩
  let : Surjective u := MorphismProperty.of_isPullback (P := @Surjective)
    (IsPullback.of_hasPullback q b).flip inferInstance
  let : IrreducibleSpace F.prestable.curve := u.surjective.irreducibleSpace u.continuous
  exact isIntegral_of_irreducibleSpace_of_isReduced F.prestable.curve

end WP.AlgebraicGeometry.MarkedCurves
