import Papers.WP.Proof.External.Classical.ActualGenericFiberSquare

/-! The affine square remains integral when functions are replaced by
rational functions on each factor. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

/-- Localize the first coordinate factor in an integral product. -/
theorem tensor_fraction_domain (K A B F : Type) [Field K] [CommRing A] [IsDomain A]
    [CommRing B] [Nontrivial B] [Algebra K A] [Algebra K B]
    [Field F] [Algebra A F] [IsFractionRing A F] [Algebra K F] [IsScalarTower K A F]
    [IsDomain (A ⊗[K] B)] : IsDomain (F ⊗[K] B) := by
  have hi : Function.Injective (algebraMap A (A ⊗[K] B)) :=
    Algebra.TensorProduct.includeLeft_injective (A := A) (S := K) (algebraMap K B).injective
  let _ : IsDomain (F ⊗[A] (A ⊗[K] B)) := generic_fiber_domain F hi
  let e := Algebra.TensorProduct.cancelBaseChange K A F F B
  exact Function.Injective.isDomain e.symm e.symm.injective

theorem function_square_domain (K A F : Type) [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Algebra K F] [IsScalarTower K A F] [IsDomain (A ⊗[K] A)] :
    IsDomain (F ⊗[K] F) := by
  let _ : IsDomain (F ⊗[K] A) := tensor_fraction_domain K A A F
  let e := Algebra.TensorProduct.comm K A F
  let _ : IsDomain (A ⊗[K] F) := Function.Injective.isDomain e e.injective
  exact tensor_fraction_domain K A F F

end WP.NefFoundations.Hyperplane
