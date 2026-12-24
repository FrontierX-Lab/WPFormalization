import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicChartDualModule
import Mathlib.RingTheory.Trace.Basic

/-! Two genuine identified coefficient rings give the same
finite-dual source line, with trace in the actual coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra

namespace WP.AlgebraicGeometry

variable {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
  [Algebra R B] [Algebra S B]
  (e : R ≃+* S) (he : ∀ a : R, algebraMap R B a = algebraMap S B (e a))

local instance finiteDualCoefficientOriginalSourceModule : Module B (Module.Dual R B) :=
  actualFiniteAlgebraDualModule

local instance finiteDualCoefficientNewSourceModule : Module B (Module.Dual S B) :=
  actualFiniteAlgebraDualModule

private def changeCoefficient (l : Module.Dual R B) : Module.Dual S B where
  toFun x := e (l x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' s x := by
    have h := he (e.symm s)
    rw [RingEquiv.apply_symm_apply] at h
    change e (l (s • x)) = s * e (l x)
    rw [Algebra.smul_def, ← h, ← Algebra.smul_def, map_smul, smul_eq_mul, map_mul,
      RingEquiv.apply_symm_apply]

private theorem changeCoefficient_apply (l : Module.Dual R B) (x : B) :
    changeCoefficient e he l x = e (l x) := rfl

include he in
private theorem changeCoefficient_inverse :
    ∀ s : S, algebraMap S B s = algebraMap R B (e.symm s) := by
  intro s
  rw [he, e.apply_symm_apply]

/-- The actual dual over an identified coefficient ring is the same
source-linear module, by applying the literal coefficient isomorphism. -/
def actualFiniteAlgebraDualCoefficientEquiv :
    Module.Dual R B ≃ₗ[B] Module.Dual S B where
  toFun := changeCoefficient e he
  invFun := changeCoefficient e.symm (changeCoefficient_inverse e he)
  left_inv := by
    intro l
    apply LinearMap.ext
    intro x
    rw [changeCoefficient_apply, changeCoefficient_apply, RingEquiv.symm_apply_apply]
  right_inv := by
    intro l
    apply LinearMap.ext
    intro x
    rw [changeCoefficient_apply, changeCoefficient_apply, RingEquiv.apply_symm_apply]
  map_add' := by
    intro l m
    apply LinearMap.ext
    intro x
    simp only [changeCoefficient_apply, LinearMap.add_apply, map_add]
  map_smul' := by
    intro a l
    apply LinearMap.ext
    intro x
    rw [changeCoefficient_apply, actualFiniteAlgebraDualModule_smul_apply]
    change e (l (a * x)) = (a • changeCoefficient e he l) x
    rw [actualFiniteAlgebraDualModule_smul_apply, changeCoefficient_apply]

/-- The identified dual is evaluated by applying the actual
coefficient ring isomorphism to the original value. -/
theorem actualFiniteAlgebraDualCoefficientEquiv_apply (l : Module.Dual R B) (x : B) :
    actualFiniteAlgebraDualCoefficientEquiv e he l x = e (l x) := rfl

/-- The actual trace is unchanged after the original coefficient
ring has been identified by its genuine isomorphism. -/
theorem actualFiniteAlgebraDualCoefficientEquiv_trace :
    actualFiniteAlgebraDualCoefficientEquiv e he (Algebra.trace R B) = Algebra.trace S B := by
  apply LinearMap.ext
  intro x
  exact Algebra.trace_eq_of_ringEquiv e (RingHom.ext fun a => (he a).symm) x

end WP.AlgebraicGeometry
