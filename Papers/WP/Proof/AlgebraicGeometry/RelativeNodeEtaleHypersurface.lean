import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeEtaleCoordinates
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.RingHom.Etale

/-! The actual hypersurface is étale over the explicit binary standard node after changing coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra KaehlerDifferential Module

namespace WP.AlgebraicGeometry

/-- Étaleness of a ring map survives quotienting by an ideal and its exact extended ideal. -/
theorem relativeNodeEtale_quotientMap {P A : Type*} [CommRing P] [CommRing A] [Algebra P A]
    [Etale P A] (I : Ideal P) : Etale (P ⧸ I) (A ⧸ I.map (algebraMap P A)) :=
  .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).symm

/-- Actual ambient étale coordinates carrying the relative equation to `uv=h` induce an étale map from the literal binary nodal ring and send each coordinate to its actual value. -/
theorem relativeNodeEtaleHypersurface_of_basis
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Smooth R A]
    (coord : Fin 2 → A) (b : Basis (Fin 2) A Ω[A⁄R])
    (hBasis : ∀ i, b i = KaehlerDifferential.D R A (coord i)) (h : R) :
    let P := MvPolynomial (Fin 2) R
    let I : Ideal P := Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C h}
    let J : Ideal A := Ideal.span {coord 0 * coord 1 - algebraMap R A h}
    ∃ f : (P ⧸ I) →ₐ[R] (A ⧸ J),
      f.toRingHom.Etale ∧ ∀ i, f (Ideal.Quotient.mk I (MvPolynomial.X i)) = Ideal.Quotient.mk J (coord i) := by
  intro P I J
  let a : P →ₐ[R] A := MvPolynomial.aeval coord
  let : Algebra P A := a.toRingHom.toAlgebra
  let : Etale P A := relativeNodeEtaleCoordinates_of_basis coord b hBasis
  let J' := I.map (algebraMap P A)
  have hJ : J' = J := by
    change Ideal.map a.toRingHom (Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C h}) = _
    rw [Ideal.map_span, Set.image_singleton]
    simp only [map_sub, map_mul]
    change Ideal.span {a (MvPolynomial.X 0) * a (MvPolynomial.X 1) - a (MvPolynomial.C h)} = J
    rw [show a (MvPolynomial.X 0) = coord 0 from MvPolynomial.aeval_X coord 0,
      show a (MvPolynomial.X 1) = coord 1 from MvPolynomial.aeval_X coord 1,
      show a (MvPolynomial.C h) = algebraMap R A h from MvPolynomial.aeval_C coord h]
  let q : (P ⧸ I) →ₐ[R] (A ⧸ J') := Ideal.quotientMapₐ J' a Ideal.le_comap_map
  let e := Ideal.quotientEquivAlgOfEq R hJ
  let φ := e.toAlgHom.comp q
  let : Etale (P ⧸ I) (A ⧸ J') := relativeNodeEtale_quotientMap I
  let : Algebra (P ⧸ I) (A ⧸ J) := φ.toRingHom.toAlgebra
  let eQ : (A ⧸ J') ≃ₐ[P ⧸ I] (A ⧸ J) :=
    { __ := e.toRingEquiv
      commutes' := fun _ => rfl }
  refine ⟨φ, ?_, ?_⟩
  · change (algebraMap (P ⧸ I) (A ⧸ J)).Etale
    exact RingHom.etale_algebraMap.mpr (Etale.of_equiv eQ)
  · intro i
    change e (Ideal.Quotient.mk J' (a (MvPolynomial.X i))) = _
    rw [Ideal.quotientEquivAlgOfEq_mk]
    exact congrArg (Ideal.Quotient.mk J) (MvPolynomial.aeval_X coord i)

end WP.AlgebraicGeometry
