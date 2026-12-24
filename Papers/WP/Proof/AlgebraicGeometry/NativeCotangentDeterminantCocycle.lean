import Papers.WP.Proof.AlgebraicGeometry.NativeCotangentDeterminantTransition

/-! Unit and cocycle laws of the native rank-one/rank-two determinant
on comparisons of presentations of the same quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra Algebra.Extension Matrix

namespace WP.AlgebraicGeometry

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {P Q T : Algebra.Extension R S}

/-- The original conormal scalars multiply on successive presentation maps. -/
theorem nativeCotangentRelationScalar_comp
    (e : S ≃ₗ[S] P.Cotangent) (e' : S ≃ₗ[S] Q.Cotangent) (e'' : S ≃ₗ[S] T.Cotangent)
    (f : P.Hom Q) (g : Q.Hom T) :
    nativeCotangentRelationScalar e e'' (g.comp f) =
      nativeCotangentRelationScalar e' e'' g * nativeCotangentRelationScalar e e' f := by
  have hf : Cotangent.map f (e 1) = nativeCotangentRelationScalar e e' f • e' 1 := by
    rw [← e'.map_smul, smul_eq_mul, mul_one]
    exact (e'.apply_symm_apply _).symm
  unfold nativeCotangentRelationScalar at *
  rw [Cotangent.map_comp, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  conv_lhs => rw [hf, map_smul, map_smul, smul_eq_mul]
  exact mul_comm _ _

/-- The transition of the cotangent determinant in the two original frames. -/
def nativeCotangentDeterminantFactor
    (B : Module.Basis (Fin 2) S P.CotangentSpace) (B' : Module.Basis (Fin 2) S Q.CotangentSpace)
    (f : P.Hom Q) (a : Sˣ) : S :=
  (LinearMap.toMatrix B B' (CotangentSpace.map f)).det * (↑a⁻¹ : S)

/-- The determinant transitions multiply in the order of the actual
composed maps and their conormal units. -/
theorem nativeCotangentDeterminantFactor_comp
    (B : Module.Basis (Fin 2) S P.CotangentSpace) (B' : Module.Basis (Fin 2) S Q.CotangentSpace)
    (B'' : Module.Basis (Fin 2) S T.CotangentSpace) (f : P.Hom Q) (g : Q.Hom T) (a b : Sˣ) :
    nativeCotangentDeterminantFactor B B'' (g.comp f) (b * a) =
      nativeCotangentDeterminantFactor B' B'' g b * nativeCotangentDeterminantFactor B B' f a := by
  unfold nativeCotangentDeterminantFactor
  rw [CotangentSpace.map_comp, LinearMap.restrictScalars_self, LinearMap.toMatrix_comp B B' B'', Matrix.det_mul]
  simp only [mul_inv_rev, Units.val_mul]
  ring

/-- In the original coordinates the identity acts as the identity on the native determinant. -/
theorem nativeCotangentDeterminantFactor_id (B : Module.Basis (Fin 2) S P.CotangentSpace) :
    nativeCotangentDeterminantFactor B B (Hom.id P) 1 = 1 := by
  simp [nativeCotangentDeterminantFactor, LinearMap.toMatrix_id]

/-- Comparison maps over the same quotient with unit conormal factors give
mutually inverse determinant factors, using actual presentation homotopy. -/
theorem nativeCotangentDeterminantFactors_inverse
    (e : S ≃ₗ[S] P.Cotangent) (e' : S ≃ₗ[S] Q.Cotangent)
    (B : Module.Basis (Fin 2) S P.CotangentSpace) (B' : Module.Basis (Fin 2) S Q.CotangentSpace)
    (f : P.Hom Q) (g : Q.Hom P) (a b : Sˣ)
    (ha : (a : S) = nativeCotangentRelationScalar e e' f)
    (hb : (b : S) = nativeCotangentRelationScalar e' e g) :
    nativeCotangentDeterminantFactor B B' f a * nativeCotangentDeterminantFactor B' B g b = 1 := by
  have hcomp : (↑(b * a) : S) = nativeCotangentRelationScalar e e (g.comp f) := by
    rw [Units.val_mul, ha, hb, nativeCotangentRelationScalar_comp e e' e f g]
  have hid : (↑(1 : Sˣ) : S) = nativeCotangentRelationScalar e e (Hom.id P) := by
    simp [nativeCotangentRelationScalar]
  have h := nativeCotangentDeterminantTransition_eq e e B B (g.comp f) (Hom.id P) (b * a) 1 hcomp hid
  change nativeCotangentDeterminantFactor B B (g.comp f) (b * a) =
    nativeCotangentDeterminantFactor B B (Hom.id P) 1 at h
  rw [nativeCotangentDeterminantFactor_comp, nativeCotangentDeterminantFactor_id, mul_comm] at h
  exact h

/-- The native determinant transition is a unit once both presentation
lifts act by units on the actual conormal modules. -/
def nativeCotangentDeterminantTransitionUnit
    (e : S ≃ₗ[S] P.Cotangent) (e' : S ≃ₗ[S] Q.Cotangent)
    (B : Module.Basis (Fin 2) S P.CotangentSpace) (B' : Module.Basis (Fin 2) S Q.CotangentSpace)
    (f : P.Hom Q) (g : Q.Hom P) (a b : Sˣ)
    (ha : (a : S) = nativeCotangentRelationScalar e e' f)
    (hb : (b : S) = nativeCotangentRelationScalar e' e g) : Sˣ where
  val := nativeCotangentDeterminantFactor B B' f a
  inv := nativeCotangentDeterminantFactor B' B g b
  val_inv := nativeCotangentDeterminantFactors_inverse e e' B B' f g a b ha hb
  inv_val := nativeCotangentDeterminantFactors_inverse e' e B' B g f b a hb ha

/-- The native determinant transition units satisfy the cocycle on the
actual composition of three framed quotient presentations. -/
theorem nativeCotangentDeterminantTransitionUnit_cocycle
    (e : S ≃ₗ[S] P.Cotangent) (e' : S ≃ₗ[S] Q.Cotangent) (e'' : S ≃ₗ[S] T.Cotangent)
    (B : Module.Basis (Fin 2) S P.CotangentSpace) (B' : Module.Basis (Fin 2) S Q.CotangentSpace)
    (B'' : Module.Basis (Fin 2) S T.CotangentSpace)
    (f : P.Hom Q) (f' : Q.Hom P) (g : Q.Hom T) (g' : T.Hom Q) (a a' b b' : Sˣ)
    (ha : (a : S) = nativeCotangentRelationScalar e e' f)
    (ha' : (a' : S) = nativeCotangentRelationScalar e' e f')
    (hb : (b : S) = nativeCotangentRelationScalar e' e'' g)
    (hb' : (b' : S) = nativeCotangentRelationScalar e'' e' g') :
    nativeCotangentDeterminantTransitionUnit e e'' B B'' (g.comp f) (f'.comp g') (b * a) (a' * b')
        (by rw [Units.val_mul, ha, hb, nativeCotangentRelationScalar_comp e e' e'' f g])
        (by rw [Units.val_mul, ha', hb', nativeCotangentRelationScalar_comp e'' e' e g' f']) =
      nativeCotangentDeterminantTransitionUnit e' e'' B' B'' g g' b b' hb hb' *
        nativeCotangentDeterminantTransitionUnit e e' B B' f f' a a' ha ha' := by
  apply Units.ext
  exact nativeCotangentDeterminantFactor_comp B B' B'' f g a b

end WP.AlgebraicGeometry
