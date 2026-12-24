import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteFieldCycleDegree
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Degree of the actual zero-cycle of a principal Cartier cut under a finite free
affine cover. The quotient schemes retain the local lengths of the cut. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

universe u
variable (K R A : Type u) [Field K] [CommRing R] [CommRing A]
variable [Algebra K R] [Algebra K A] [Algebra R A] [IsScalarTower K R A]

/-- The ideal of the actual pulled-back affine Cartier equation is the
extended vanishing ideal. -/
theorem actualAffineCartierCut_pullback_ideal (t : R) :
    (Ideal.span {t}).map (algebraMap R A) = Ideal.span {algebraMap R A t} := by
  rw [Ideal.map_span, Set.image_singleton]

/-- A regular affine Cartier equation remains regular under flat pullback. -/
theorem actualAffineCartierCut_pullback_regular [Module.Flat R A] (t : R)
    (ht : IsRegular t) : IsRegular (algebraMap R A t) := by
  have h : IsSMulRegular A t := Module.Flat.isSMulRegular_of_isRegular ht
  refine ⟨?_, ?_⟩
  · simpa only [IsLeftRegular, IsSMulRegular, Algebra.smul_def] using h
  · simpa only [IsRightRegular, IsSMulRegular, Algebra.smul_def, mul_comm] using h

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The actual affine quotient by the pulled-back Cartier equation is the scheme-theoretic
pullback of the original affine Cartier cut. -/
theorem actualAffineCartierCut_isPullback (t : R) :
    let B := R ⧸ Ideal.span {t}
    let C := A ⧸ (Ideal.span {t}).map (algebraMap R A)
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap A C)))
      (Spec.map (CommRingCat.ofHom (algebraMap B C)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
  let I : Ideal R := Ideal.span {t}
  let B := R ⧸ I
  let C := A ⧸ I.map (algebraMap R A)
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I
  have h : Algebra.IsPushout R B A C := Algebra.IsPushout.of_equiv e.symm (by
    ext x
    apply e.injective
    change e (e.symm (1 ⊗ₜ[R] x)) = e (Ideal.Quotient.mk _ x)
    rw [e.apply_symm_apply]
    rfl)
  have H := CommRingCat.isPushout_iff_isPushout.mpr h
  exact H.op.map Scheme.Spec

private def cutCoordinateEquiv [Module.Free R A] (t : R) :
    (A ⧸ (Ideal.span {t}).map (algebraMap R A)) ≃ₗ[K]
      (Module.Free.ChooseBasisIndex R A →₀ (R ⧸ Ideal.span {t})) := by
  let I : Ideal R := Ideal.span {t}
  let B := R ⧸ I
  let C := A ⧸ I.map (algebraMap R A)
  let : IsScalarTower K B C := IsScalarTower.of_algebraMap_eq' (by
    ext k
    change Ideal.Quotient.mk _ (algebraMap K A k) =
      algebraMap B C (Ideal.Quotient.mk I (algebraMap K R k))
    rw [Ideal.Quotient.algebraMap_quotient_map_quotient, IsScalarTower.algebraMap_apply K R A])
  let e := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A (Ideal.span {t})).toLinearEquiv
  let b := (Algebra.TensorProduct.basis (R ⧸ Ideal.span {t}) (Module.Free.chooseBasis R A)).repr
  exact e.restrictScalars K ≪≫ₗ b.restrictScalars K

/-- Finiteness of the base Cartier divisor over the ground field implies finiteness
of the actual pulled-back divisor when the cover is finite free. -/
theorem actualAffineCartierCut_pullback_coordinate_finite [Module.Free R A] [Module.Finite R A]
    (t : R) [Module.Finite K (R ⧸ Ideal.span {t})] :
    Module.Finite K (A ⧸ (Ideal.span {t}).map (algebraMap R A)) := by
  let e := cutCoordinateEquiv K R A t
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

/-- The length-weighted degree of the actual scheme cut by a pulled-back principal
Cartier equation is the finite free rank times the degree of the original cut. -/
theorem actualAffineCartierCutFundamentalCycle_degreeScaling [Nontrivial R]
    [Module.Free R A] [Module.Finite R A] (t : R) [Module.Finite K (R ⧸ Ideal.span {t})] :
    let B := R ⧸ Ideal.span {t}
    let C := A ⧸ (Ideal.span {t}).map (algebraMap R A)
    letI : Module.Finite K C := actualAffineCartierCut_pullback_coordinate_finite K R A t
    actualProperCycleDegree (actualAffineFieldMap K C) (actualFiniteFieldFundamentalCycle K C) =
      (Module.finrank R A : ℤ) * actualProperCycleDegree
        (actualAffineFieldMap K B) (actualFiniteFieldFundamentalCycle K B) := by
  dsimp only
  rw [actualFiniteFieldFundamentalCycle_degree, actualFiniteFieldFundamentalCycle_degree]
  exact_mod_cast calc
    Module.finrank K _ = Module.finrank K
        (Module.Free.ChooseBasisIndex R A →₀ (R ⧸ Ideal.span {t})) :=
      (cutCoordinateEquiv K R A t).finrank_eq
    _ = Module.finrank R A * Module.finrank K (R ⧸ Ideal.span {t}) := by
      rw [Module.finrank_finsupp, Module.finrank_eq_card_basis (Module.Free.chooseBasis R A)]

end WP.AlgebraicGeometry
