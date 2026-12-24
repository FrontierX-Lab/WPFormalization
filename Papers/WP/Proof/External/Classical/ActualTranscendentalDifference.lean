import Papers.WP.Proof.External.Classical.ActualFlatTensorCoordinate

/-! Differences of transcendental coordinates are regular on a relative square. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {R A F : Type} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [Algebra R A]
    [Field F] [Algebra R F] {y : A}

/-- Evaluate the polynomial variable in a field containing the first copy
of the algebra. This base change is flat by transcendence. -/
theorem difference_regular_in_field (f : A →ₐ[R] F) (hf : Function.Injective f)
    (hy : Transcendental R y) :
    IsLeftRegular (f y ⊗ₜ[R] (1 : A) - 1 ⊗ₜ[R] y) := by
  let u := f.comp (aeval (R := R) y)
  have hu : Function.Injective u := hf.comp (transcendental_iff_injective.mp hy)
  have hflat : u.toRingHom.Flat := flat_to_field _ hu
  let j := Algebra.TensorProduct.map u (AlgHom.id R A)
  let _ : IsDomain (R[X] ⊗[R] A) := polynomial_tensor_domain R A
  have hj : j.toRingHom.Flat :=
    RingHom.Flat.tensorProductMap (f := u) (g := AlgHom.id R A) hflat (RingHom.Flat.id A)
  have h := regular_map_of_flat j.toRingHom hj _ (polynomial_difference_nonzero R y)
  change IsLeftRegular (j ((Polynomial.X : R[X]) ⊗ₜ[R] (1 : A) - 1 ⊗ₜ[R] y)) at h
  simp only [j, map_sub, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one] at h
  simpa only [u, AlgHom.comp_apply, aeval_X] using h

/-- Pull regularity back along the injection into the first fraction field.
The product algebra itself may have zero divisors. -/
theorem difference_regular [Module.Flat R A] (hy : Transcendental R y) :
    IsLeftRegular (difference R y) := by
  let f := IsScalarTower.toAlgHom R A (FractionRing A)
  have hf : Function.Injective f := IsFractionRing.injective A _
  let j := Algebra.TensorProduct.map f (AlgHom.id R A)
  have hj : Function.Injective j := TensorProduct.map_injective_of_flat_flat_of_isDomain
    f.toLinearMap (AlgHom.id R A).toLinearMap hf Function.injective_id
  have he : j (difference R y) = f y ⊗ₜ[R] (1 : A) - 1 ⊗ₜ[R] y := by
    simp only [j, difference, map_sub, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  intro u v huv
  apply hj
  apply difference_regular_in_field f hf hy
  rw [← he]
  change j (difference R y) * j u = j (difference R y) * j v
  rw [← map_mul, ← map_mul]
  exact congrArg j huv

end WP.NefFoundations.Hyperplane
