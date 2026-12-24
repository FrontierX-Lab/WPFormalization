import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Noetherian.Basic

/-! A finite module over a Noetherian domain is free on an actual
principal open containing its generic point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open TensorProduct
open scoped TensorProduct nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

/-- After an actual principal affine localization of the original domain,
scalar extension of the original finite module is a free module. -/
theorem exists_actualFiniteModule_genericFree
    (R M : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ a : R, a ≠ 0 ∧ Module.Free (Localization.Away a) (Localization.Away a ⊗[R] M) := by
  let S := R⁰
  let F := FractionRing R
  let M' := LocalizedModule S M
  let m := LocalizedModule.mkLinearMap S M
  let : Module.Free F (F ⊗[R] M) := inferInstance
  let : Module.Free F M' :=
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct S M).symm
  let : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  obtain ⟨a, ha, hFree, _⟩ :=
    Module.FinitePresentation.exists_free_localizedModule_powers S m F
  let := hFree
  exact ⟨a, mem_nonZeroDivisors_iff_ne_zero.mp ha,
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct (Submonoid.powers a) M)⟩

end WP.AlgebraicGeometry.MarkedCurves
