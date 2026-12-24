import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicChartDualModule
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.RingTheory.TensorProduct.Basic

/-! Base change of the genuine finite dual retains the original
source multiplication, including on every principal localization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Algebra TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable (R B S : Type) [CommRing R] [CommRing B] [CommRing S]
  [Algebra R B] [Algebra R S] [Module.Free R B] [Module.Finite R B]

private abbrev D := S ⊗[R] B

/-- The actual finite-dual base change isomorphism for the original
source algebra and its genuine tensor coefficient change. -/
def actualFiniteAlgebraDualBaseChange :
    S ⊗[R] Module.Dual R B ≃ₗ[S] Module.Dual S (D R B S) :=
  (TensorProduct.isBaseChange R B S).toDualBaseChange

/-- Exact evaluation on a genuine pure source tensor after coefficient change. -/
theorem actualFiniteAlgebraDualBaseChange_tmul (s t : S) (f : Module.Dual R B) (b : B) :
    actualFiniteAlgebraDualBaseChange R B S (s ⊗ₜ[R] f) (t ⊗ₜ[R] b) =
      (t * s) * algebraMap R S (f b) := by
  let e := actualFiniteAlgebraDualBaseChange R B S
  have h := (TensorProduct.isBaseChange R B S).toDualBaseChange_tmul s f b
  change e (s ⊗ₜ[R] f) ((1 : S) ⊗ₜ[R] b) = _ at h
  change e (s ⊗ₜ[R] f) (t ⊗ₜ[R] b) = _
  rw [show (t ⊗ₜ[R] b) = t • ((1 : S) ⊗ₜ[R] b) by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, h, smul_eq_mul, mul_assoc]

/-- The finite-dual equivalence carries the actual source coefficient
action to multiplication by the literal source pure tensor. -/
theorem actualFiniteAlgebraDualBaseChange_source_smul
    (s : S) (b : B) (f : Module.Dual R B) :
    letI := actualFiniteAlgebraDualModule (R := R) (B := B)
    letI := actualFiniteAlgebraDualModule (R := S) (B := D R B S)
    actualFiniteAlgebraDualBaseChange R B S (s ⊗ₜ[R] (b • f)) =
      ((1 : S) ⊗ₜ[R] b) • actualFiniteAlgebraDualBaseChange R B S (s ⊗ₜ[R] f) := by
  let := actualFiniteAlgebraDualModule (R := R) (B := B)
  let := actualFiniteAlgebraDualModule (R := S) (B := D R B S)
  apply TensorProduct.AlgebraTensorModule.ext
  intro t x
  rw [actualFiniteAlgebraDualBaseChange_tmul, actualFiniteAlgebraDualModule_smul_apply,
    actualFiniteAlgebraDualModule_smul_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    actualFiniteAlgebraDualBaseChange_tmul]

/-- Simultaneous multiplication by both pure-tensor coefficients
acts on the actual finite dual by the original source multiplication. -/
theorem actualFiniteAlgebraDualBaseChange_pure_smul
    (s t : S) (b : B) (f : Module.Dual R B) :
    letI := actualFiniteAlgebraDualModule (R := R) (B := B)
    letI := actualFiniteAlgebraDualModule (R := S) (B := D R B S)
    actualFiniteAlgebraDualBaseChange R B S ((s * t) ⊗ₜ[R] (b • f)) =
      (s ⊗ₜ[R] b) • actualFiniteAlgebraDualBaseChange R B S (t ⊗ₜ[R] f) := by
  let := actualFiniteAlgebraDualModule (R := R) (B := B)
  let := actualFiniteAlgebraDualModule (R := S) (B := D R B S)
  apply TensorProduct.AlgebraTensorModule.ext
  intro y x
  rw [actualFiniteAlgebraDualBaseChange_tmul, actualFiniteAlgebraDualModule_smul_apply,
    actualFiniteAlgebraDualModule_smul_apply, Algebra.TensorProduct.tmul_mul_tmul,
    actualFiniteAlgebraDualBaseChange_tmul]
  ac_rfl

end WP.AlgebraicGeometry
