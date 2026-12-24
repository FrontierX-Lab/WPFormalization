import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! The actual section conormal as extension of scalars of its augmentation ideal. -/

noncomputable section
set_option autoImplicit false

open TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S R : Type} [CommRing S] [CommRing R] [Algebra S R]

/-- Pullback of the actual affine section ideal is its original conormal. -/
def affineSectionTensorConormal (hε : Function.Surjective (algebraMap S R)) :
    (R ⊗[S] ↥(RingHom.ker (algebraMap S R))) ≃ₗ[S] (RingHom.ker (algebraMap S R)).Cotangent := by
  let I := RingHom.ker (algebraMap S R)
  let e : (S ⧸ I) ≃ₐ[S] R := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId S R) hε
  exact ((TensorProduct.congr e.symm.toLinearEquiv (LinearEquiv.refl S I)).trans
    (TensorProduct.quotTensorEquivQuotSMul I I))

theorem affineSectionTensorConormal_one_tmul (hε : Function.Surjective (algebraMap S R))
    (a : RingHom.ker (algebraMap S R)) :
    affineSectionTensorConormal hε ((1 : R) ⊗ₜ[S] a) =
      (RingHom.ker (algebraMap S R)).toCotangent a := by
  let I := RingHom.ker (algebraMap S R)
  let e : (S ⧸ I) ≃ₐ[S] R := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId S R) hε
  change TensorProduct.quotTensorEquivQuotSMul I I (e.symm 1 ⊗ₜ[S] a) = I.toCotangent a
  rw [map_one]
  exact TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I a

end WP.AlgebraicGeometry.MarkedCurves
