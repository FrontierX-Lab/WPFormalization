import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeAmbientPolynomialFibre

/-! The ambient polynomial fibre comparison preserves the actual quotient coefficient algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra

namespace WP.AlgebraicGeometry

private theorem formallyEtaleRingEquiv {P Q : Type} [CommRing P] [CommRing Q]
    (e : P ≃+* Q) : e.toRingHom.FormallyEtale := by
  let : Algebra P Q := e.toRingHom.toAlgebra
  have h : RingHom.ker (algebraMap P Q) = ⊥ := (RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective
  apply (FormallyEtale.iff_of_surjective e.surjective).mpr
  rw [h]
  exact Ideal.mul_bot _

/-- The actual formally étale algebra remains formally étale over the quotient of its base. -/
theorem relativeNodeFormallyEtaleQuotientMap {P A : Type*} [CommRing P] [CommRing A] [Algebra P A]
    [FormallyEtale P A] (I : Ideal P) : FormallyEtale (P ⧸ I) (A ⧸ I.map (algebraMap P A)) :=
  FormallyEtale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).symm

/-- The actual canonical fibre-coordinate map of the formally étale ambient preserves the literal quotient coefficients and both old coordinates. -/
theorem relativeNodeAmbientFibre_algHom
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra (MvPolynomial (Fin 2) R) A] [IsScalarTower R (MvPolynomial (Fin 2) R) A]
    [FormallyEtale (MvPolynomial (Fin 2) R) A] (m : Ideal R) :
    let J := m.map (algebraMap R A)
    ∃ j : MvPolynomial (Fin 2) (R ⧸ m) →ₐ[R ⧸ m] (A ⧸ J), j.toRingHom.FormallyEtale ∧ ∀ i,
      j (MvPolynomial.X i) = Ideal.Quotient.mk J (algebraMap (MvPolynomial (Fin 2) R) A (MvPolynomial.X i)) := by
  intro J
  let P := MvPolynomial (Fin 2) R
  let I := m.map (algebraMap R P)
  let J' := I.map (algebraMap P A)
  let K := R ⧸ m
  let e := relativeNodePolynomialFibreEquiv R m
  have hJ : J' = J := by
    change (m.map (algebraMap R P)).map (algebraMap P A) = m.map (algebraMap R A)
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R P A]
  let eA := Ideal.quotientEquivAlgOfEq R hJ
  let q := algebraMap (P ⧸ I) (A ⧸ J')
  let qR : (P ⧸ I) →ₐ[R] (A ⧸ J) :=
    eA.toAlgHom.comp (Ideal.quotientMapₐ J' (IsScalarTower.toAlgHom R P A) Ideal.le_comap_map)
  let qK : (P ⧸ I) →ₐ[K] (A ⧸ J) := qR.extendScalarsOfSurjective (R := R)
    (S := K) Ideal.Quotient.mk_surjective
  let j := qK.comp e.symm.toAlgHom
  have he : e.symm.toRingHom.FormallyEtale := formallyEtaleRingEquiv e.symm.toRingEquiv
  have hq₀ : FormallyEtale (P ⧸ I) (A ⧸ J') := relativeNodeFormallyEtaleQuotientMap I
  have hq : q.FormallyEtale := RingHom.formallyEtale_algebraMap.mpr hq₀
  have heA : eA.toRingHom.FormallyEtale := formallyEtaleRingEquiv eA.toRingEquiv
  have hj : j.toRingHom.FormallyEtale := by
    change ((eA.toRingHom.comp q).comp e.symm.toRingHom).FormallyEtale
    exact he.comp (hq.comp heA)
  refine ⟨j, hj, ?_⟩
  intro i
  have hi : e.symm (MvPolynomial.X i) = Ideal.Quotient.mk I (MvPolynomial.X i) :=
    e.symm_apply_eq.mpr (relativeNodePolynomialFibreEquiv_X R m i).symm
  change eA (q (e.symm (MvPolynomial.X i))) = _
  rw [hi]
  rfl

end WP.AlgebraicGeometry
