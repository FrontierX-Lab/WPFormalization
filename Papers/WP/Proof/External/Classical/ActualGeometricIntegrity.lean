import Papers.WP.Proof.External.Classical.ActualAlgebraicExtensionDomain

/-! An integral square in characteristic zero proves geometric integrality. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]


theorem extension_domain_of_injective {E F : Type}
    [CommRing E] [Algebra K E] [CommRing F] [Algebra K F] (f : E →ₐ[K] F)
    (hf : Function.Injective f) [IsDomain (F ⊗[K] A)] : IsDomain (E ⊗[K] A) := by
  let g := Algebra.TensorProduct.map f (AlgHom.id K A)
  have hg : Function.Injective g := TensorProduct.map_injective_of_flat_flat_of_isDomain
    f.toLinearMap (AlgHom.id K A).toLinearMap hf Function.injective_id
  exact Function.Injective.isDomain g hg

theorem integral_square_algebraic_extension (K A E : Type)
    [Field K] [CharZero K] [CommRing A] [Algebra K A] [IsDomain A] [IsDomain (A ⊗[K] A)]
    [Field E] [Algebra K E] [Algebra.IsAlgebraic K E] : IsDomain (E ⊗[K] A) := by
  let _ : IsIntegrallyClosedIn K (FractionRing A) :=
    constants_of_function_field K A (FractionRing A)
  let _ : IsDomain (FractionRing A ⊗[K] E) := algebraic_tensor_domain K _ E
  let j := IsScalarTower.toAlgHom K A (FractionRing A)
  let _ : IsDomain (A ⊗[K] E) := extension_domain_of_injective j (IsFractionRing.injective A _)
  let e := Algebra.TensorProduct.comm K E A
  exact Function.Injective.isDomain e e.injective

/-- Geometric integrality can be checked over the algebraic closure:
over that field, specialization at rational points works for every extension. -/
theorem geometric_domain_of_closure (K A E : Type)
    [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [IsDomain (AlgebraicClosure K ⊗[K] A)] [Field E] [Algebra K E] :
    IsDomain (E ⊗[K] A) := by
  let L := AlgebraicClosure K
  let Ω := AlgebraicClosure E
  let f : L →ₐ[K] Ω := IsAlgClosed.lift
  let _ : Algebra L Ω := f.toRingHom.toAlgebra
  let _ : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  let _ : IsDomain ((L ⊗[K] A) ⊗[L] Ω) := tensor_domain_via_points L _ Ω
  let e := Algebra.TensorProduct.comm L Ω (L ⊗[K] A)
  let _ : IsDomain (Ω ⊗[L] (L ⊗[K] A)) := Function.Injective.isDomain e e.injective
  let g := Algebra.TensorProduct.cancelBaseChange K L Ω Ω A
  let _ : IsDomain (Ω ⊗[K] A) := Function.Injective.isDomain g.symm g.symm.injective
  let j := IsScalarTower.toAlgHom K E Ω
  exact extension_domain_of_injective j j.injective

theorem geometric_domain_of_square (K A E : Type)
    [Field K] [CharZero K] [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    [IsDomain (A ⊗[K] A)] [Field E] [Algebra K E] : IsDomain (E ⊗[K] A) := by
  let _ : IsDomain (AlgebraicClosure K ⊗[K] A) :=
    integral_square_algebraic_extension K A (AlgebraicClosure K)
  exact geometric_domain_of_closure K A E

end WP.NefFoundations.Hyperplane
