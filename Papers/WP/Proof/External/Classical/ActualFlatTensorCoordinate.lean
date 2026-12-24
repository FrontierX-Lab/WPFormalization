import Papers.WP.Proof.External.Classical.ActualDiagonalCoordinateKernel

/-! A polynomial coordinate difference remains regular after an injective map to a field. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {R A F : Type} [CommRing R] [CommRing A] [Field F]

/-- An injective homomorphism to a field factors through the fraction field. -/
theorem flat_to_field [IsDomain R] (j : R →+* F) (hj : Function.Injective j) : j.Flat := by
  let _ := j.toAlgebra
  let u : FractionRing R →+* F := IsFractionRing.lift hj
  let _ := u.toAlgebra
  let _ : IsScalarTower R (FractionRing R) F :=
    IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap hj r).symm
  let _ : Module.Flat R (FractionRing R) := IsLocalization.flat _ (nonZeroDivisors R)
  exact Module.Flat.trans R (FractionRing R) F

/-- A regular coefficient remains regular under flat change of scalars. -/
theorem regular_map_of_flat [IsDomain R] (j : R →+* A) (hj : j.Flat)
    (r : R) (hr : r ≠ 0) : IsLeftRegular (j r) := by
  let _ := j.toAlgebra
  let _ : Module.Flat R A := hj
  exact Module.Flat.isSMulRegular_of_nonZeroDivisors
    (M := A) (mem_nonZeroDivisors_of_ne_zero hr)

variable [IsDomain A]

/-- A polynomial variable on the first factor is an ordinary free
variable over the second factor. -/
theorem polynomial_tensor_domain (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    [IsDomain A] : IsDomain (R[X] ⊗[R] A) := by
  let e := Algebra.TensorProduct.comm R R[X] A
  let f := Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[R] A)
    (MvPolynomial.uniqueAlgEquiv R Unit).symm
  let g := MvPolynomial.algebraTensorAlgEquiv (σ := Unit) R A
  let _ : IsDomain (A ⊗[R] MvPolynomial Unit R) := Function.Injective.isDomain g g.injective
  let _ : IsDomain (A ⊗[R] R[X]) := Function.Injective.isDomain f f.injective
  exact Function.Injective.isDomain e e.injective

/-- Specializing the free variable to the other coordinate plus one
shows the difference is a nonzero polynomial on the product. -/
theorem polynomial_difference_nonzero (R : Type) [CommRing R] [Algebra R A] (y : A) :
    (Polynomial.X : R[X]) ⊗ₜ[R] (1 : A) - 1 ⊗ₜ[R] y ≠ 0 := by
  let f := Algebra.TensorProduct.lift (aeval (R := R) (y + 1)) (AlgHom.id R A)
    (fun _ _ => Commute.all _ _)
  intro h
  have he := congrArg f h
  simp only [f, map_sub, Algebra.TensorProduct.lift_tmul, aeval_X,
    AlgHom.id_apply, map_one, mul_one, one_mul, map_zero, add_sub_cancel_left] at he
  exact one_ne_zero he

end WP.NefFoundations.Hyperplane
