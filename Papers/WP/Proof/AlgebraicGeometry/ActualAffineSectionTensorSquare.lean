import Mathlib.RingTheory.TensorProduct.Maps

/-! Testing an affine coefficient pullback over a scalar extension on its
structural scalars and its original unscaled coefficients determines the
entire corresponding tensor map. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {S D T A X Y : Type} [CommRing S] [CommRing D] [CommRing T] [CommRing A]
  [CommRing X] [CommRing Y] [Algebra S D] [Algebra S T] [Algebra S A]
  [Algebra D X] [Algebra T Y]

/-- A change of affine coefficients commutes with the two actual scalar
extension comparisons once it agrees on scalars and original sections. -/
theorem affineSectionTensorSquare_of_scalars_and_sections
    (k : D →ₐ[S] T) (e : (D ⊗[S] A) ≃ₐ[D] X) (e' : (T ⊗[S] A) ≃ₐ[T] Y)
    (u : X →+* Y)
    (hScalar : ∀ d : D, u (algebraMap D X d) = algebraMap T Y (k d))
    (hSection : ∀ x : A, u (e ((1 : D) ⊗ₜ[S] x)) = e' ((1 : T) ⊗ₜ[S] x)) :
    u.comp e.toRingEquiv.toRingHom =
      e'.toRingEquiv.toRingHom.comp (Algebra.TensorProduct.map k (AlgHom.id S A)).toRingHom := by
  apply RingHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul d x =>
    change u (e (d ⊗ₜ[S] x)) = e' (Algebra.TensorProduct.map k (AlgHom.id S A) (d ⊗ₜ[S] x))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    have h₁ : d ⊗ₜ[S] x = algebraMap D (D ⊗[S] A) d * ((1 : D) ⊗ₜ[S] x) := by
      change d ⊗ₜ[S] x = (d ⊗ₜ[S] (1 : A)) * ((1 : D) ⊗ₜ[S] x)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have h₂ : (k d) ⊗ₜ[S] x = algebraMap T (T ⊗[S] A) (k d) * ((1 : T) ⊗ₜ[S] x) := by
      change (k d) ⊗ₜ[S] x = (k d ⊗ₜ[S] (1 : A)) * ((1 : T) ⊗ₜ[S] x)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h₁, h₂, map_mul, e.commutes, map_mul, hScalar, hSection, map_mul, e'.commutes]

end WP.AlgebraicGeometry.AffineDescent.AffineCech
