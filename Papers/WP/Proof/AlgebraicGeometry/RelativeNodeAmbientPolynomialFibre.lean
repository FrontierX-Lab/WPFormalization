import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeEtaleHypersurface
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! The precise standard étale ambient fibre over the true coefficient quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra TensorProduct

namespace WP.AlgebraicGeometry

/-- The actual binary polynomial fibre is the polynomial ring over the original coefficient quotient. -/
def relativeNodePolynomialFibreEquiv (R : Type*) [CommRing R] (m : Ideal R) :
    (MvPolynomial (Fin 2) R ⧸ m.map (algebraMap R (MvPolynomial (Fin 2) R))) ≃ₐ[R ⧸ m]
      MvPolynomial (Fin 2) (R ⧸ m) :=
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (MvPolynomial (Fin 2) R) m).trans
    (MvPolynomial.algebraTensorAlgEquiv R (R ⧸ m))

/-- The genuine polynomial fibre equivalence takes each original ambient coordinate to the same numbered coordinate. -/
theorem relativeNodePolynomialFibreEquiv_X (R : Type*) [CommRing R] (m : Ideal R) (i : Fin 2) :
    relativeNodePolynomialFibreEquiv R m (Ideal.Quotient.mk _ (MvPolynomial.X i)) = MvPolynomial.X i := by
  rw [relativeNodePolynomialFibreEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk,
    MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_X]

private theorem formallyEtaleRingEquiv {P Q : Type} [CommRing P] [CommRing Q]
    (e : P ≃+* Q) : e.toRingHom.FormallyEtale := by
  let : Algebra P Q := e.toRingHom.toAlgebra
  have h : RingHom.ker (algebraMap P Q) = ⊥ := (RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective
  apply (FormallyEtale.iff_of_surjective e.surjective).mpr
  rw [h]
  exact Ideal.mul_bot _

private theorem formallyEtaleAmbientQuotient {P A : Type} [CommRing P] [CommRing A] [Algebra P A]
    [FormallyEtale P A] (I : Ideal P) : FormallyEtale (P ⧸ I) (A ⧸ I.map (algebraMap P A)) :=
  .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).symm

/-- The actual formally étale ambient fibre is formally étale over the binary polynomial residue coordinates and preserves both chosen functions. -/
theorem relativeNodeAmbientFibre_formallyEtaleCoordinates
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra (MvPolynomial (Fin 2) R) A] [IsScalarTower R (MvPolynomial (Fin 2) R) A]
    [FormallyEtale (MvPolynomial (Fin 2) R) A] (m : Ideal R) :
    let J := m.map (algebraMap R A)
    ∃ j : MvPolynomial (Fin 2) (R ⧸ m) →+* (A ⧸ J), j.FormallyEtale ∧ ∀ i,
      j (MvPolynomial.X i) = Ideal.Quotient.mk J (algebraMap (MvPolynomial (Fin 2) R) A (MvPolynomial.X i)) := by
  intro J
  let P := MvPolynomial (Fin 2) R
  let I := m.map (algebraMap R P)
  let J' := I.map (algebraMap P A)
  let e := relativeNodePolynomialFibreEquiv R m
  have hJ : J' = J := by
    change (m.map (algebraMap R P)).map (algebraMap P A) = m.map (algebraMap R A)
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R P A]
  let eA := Ideal.quotientEquivAlgOfEq R hJ
  let q := algebraMap (P ⧸ I) (A ⧸ J')
  let j := eA.toRingHom.comp (q.comp e.symm.toRingHom)
  have he : e.symm.toRingHom.FormallyEtale := formallyEtaleRingEquiv e.symm.toRingEquiv
  have hq : q.FormallyEtale := RingHom.formallyEtale_algebraMap.mpr (formallyEtaleAmbientQuotient I)
  have heA : eA.toRingHom.FormallyEtale := formallyEtaleRingEquiv eA.toRingEquiv
  refine ⟨j, (he.comp hq).comp heA, ?_⟩
  intro i
  have hi : e.symm (MvPolynomial.X i) = Ideal.Quotient.mk I (MvPolynomial.X i) :=
    e.symm_apply_eq.mpr (relativeNodePolynomialFibreEquiv_X R m i).symm
  change eA (q (e.symm (MvPolynomial.X i))) = _
  rw [hi]
  rfl

end WP.AlgebraicGeometry
