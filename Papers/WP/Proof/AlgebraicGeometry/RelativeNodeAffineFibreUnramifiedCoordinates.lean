import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeOriginalAffineEquation
import Mathlib.RingTheory.Unramified.Basic

/-! The exact coordinates supplied by an original split fibre chart are unramified over the actual binary polynomial ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra

namespace WP.AlgebraicGeometry

/-- The actual affine split node in numbered binary polynomial coordinates. -/
abbrev RelativeNodeBinaryFibreRing (K : Type*) [CommRing K] :=
  MvPolynomial (Fin 2) K ⧸ Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) K))

/-- The original binary coordinates of an actual étale fibre chart give the unramified polynomial-coordinate map over the original base. -/
theorem relativeNodeAffineFibre_unramifiedCoordinates
    {R K B : Type*} [CommRing R] [CommRing K] [CommRing B] [Algebra R K]
    [Algebra R B] [Algebra (RelativeNodeBinaryFibreRing K) B]
    [IsScalarTower R (RelativeNodeBinaryFibreRing K) B] [FormallyEtale (RelativeNodeBinaryFibreRing K) B]
    (hSurj : Function.Surjective (algebraMap R K)) :
    let w : Fin 2 → B := fun i => algebraMap (RelativeNodeBinaryFibreRing K) B
      (Ideal.Quotient.mk _ (MvPolynomial.X i))
    letI : Algebra (MvPolynomial (Fin 2) R) B := (MvPolynomial.aeval w).toRingHom.toAlgebra
    FormallyUnramified (MvPolynomial (Fin 2) R) B := by
  intro w
  let P := MvPolynomial (Fin 2) R
  let N := RelativeNodeBinaryFibreRing K
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) K))
  let q : MvPolynomial (Fin 2) K →ₐ[R] N := Ideal.Quotient.mkₐ R I
  let f : P →ₐ[R] N := q.comp (MvPolynomial.mapAlgHom (Algebra.ofId R K))
  let g : N →ₐ[R] B := IsScalarTower.toAlgHom R N B
  let j : P →ₐ[R] B := MvPolynomial.aeval w
  let fAlg := f.toRingHom.toAlgebra
  let jAlg := j.toRingHom.toAlgebra
  let : Algebra P N := fAlg
  let : Algebra P B := jAlg
  let : SMul P N := fAlg.toSMul
  let : SMul P B := jAlg.toSMul
  have hEq : g.comp f = j := by
    apply MvPolynomial.algHom_ext
    intro i
    change g (q (MvPolynomial.map (algebraMap R K) (MvPolynomial.X i))) =
      MvPolynomial.aeval w (MvPolynomial.X i)
    rw [MvPolynomial.map_X, MvPolynomial.aeval_X]
    rfl
  let : IsScalarTower P N B := IsScalarTower.of_algebraMap_eq (R := P) (S := N) (A := B)
    (AlgHom.congr_fun hEq.symm)
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective.comp (MvPolynomial.map_surjective _ hSurj)
  let : FormallyUnramified P N := FormallyUnramified.of_surjective (Algebra.ofId P N) hf
  exact FormallyUnramified.comp P N B

end WP.AlgebraicGeometry
