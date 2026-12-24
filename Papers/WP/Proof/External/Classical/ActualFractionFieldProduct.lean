import Papers.WP.Proof.External.Classical.ActualDominantHyperplane

/-! Dominance and integrality pass to the generic fiber and its double product. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

open scoped nonZeroDivisors

variable (L : Type) [Field L] [Algebra K L] [IsFractionRing K L]

/-- A dominant map of affine integral schemes has a nonempty integral generic fiber. -/
theorem generic_fiber_domain [IsDomain A] (hi : Function.Injective (algebraMap K A)) :
    IsDomain (L ⊗[K] A) := by
  have hs : Algebra.algebraMapSubmonoid A K⁰ ≤ A⁰ :=
    Submonoid.map_le_iff_le_comap.mpr
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective (algebraMap K A) hi)
  let _ : IsDomain (A ⊗[K] L) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (A ⊗[K] L) hs
  let e := Algebra.TensorProduct.comm K L A
  exact Function.Injective.isDomain e e.injective

/-- A dominant map with integral double incidence scheme has an integral
double generic fiber. -/
theorem generic_square_domain [IsDomain (A ⊗[K] A)]
    (hi : Function.Injective (algebraMap K A)) :
    IsDomain ((L ⊗[K] A) ⊗[L] (L ⊗[K] A)) := by
  have hs : Function.Injective (algebraMap K (A ⊗[K] A)) := by
    intro x y h
    have ht := congrArg (Algebra.TensorProduct.lmul' K (S := A)) h
    rw [AlgHom.commutes, AlgHom.commutes] at ht
    exact hi ht
  let _ : IsDomain (L ⊗[K] (A ⊗[K] A)) := generic_fiber_domain L hs
  let e := Algebra.TensorProduct.cancelBaseChange K L L (L ⊗[K] A) A
  let f := Algebra.TensorProduct.assoc K K L L A A
  exact Function.Injective.isDomain (e.trans f) (e.trans f).injective

end WP.NefFoundations.Hyperplane
