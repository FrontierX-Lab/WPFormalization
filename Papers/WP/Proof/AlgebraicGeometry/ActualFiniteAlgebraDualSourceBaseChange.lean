import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAlgebraDualBaseChange
import Mathlib.RingTheory.Trace.Basic

/-! The true coefficient base change of a finite dual is linear over
the base-changed source algebra, not just the new coefficient ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable (R B S : Type) [CommRing R] [CommRing B] [CommRing S]
  [Algebra R B] [Algebra R S] [Module.Free R B] [Module.Finite R B]

private abbrev D := S ⊗[R] B
private abbrev M := Module.Dual R B
private abbrev N := Module.Dual S (D R B S)

local instance actualFiniteDualSourceModule : Module B (M R B) :=
  actualFiniteAlgebraDualModule

local instance actualFiniteDualChangedSourceModule : Module (D R B S) (N R B S) :=
  actualFiniteAlgebraDualModule

local instance actualFiniteDualSourceAlgebra : Algebra B (D R B S) :=
  Algebra.TensorProduct.rightAlgebra

local instance actualFiniteDualSourceTower : IsScalarTower R B (M R B) := by
  apply IsScalarTower.of_algebraMap_smul
  intro r f
  apply LinearMap.ext
  intro x
  rw [actualFiniteAlgebraDualModule_smul_apply]
  change f (algebraMap R B r * x) = r • f x
  rw [← Algebra.smul_def, map_smul]

private def flipSource : D R B S ≃ₐ[B] B ⊗[R] S :=
  AlgEquiv.ofRingEquiv (R := B) (A₁ := D R B S) (A₂ := B ⊗[R] S)
    (f := (Algebra.TensorProduct.comm R S B).toRingEquiv) fun b => by
    change Algebra.TensorProduct.comm R S B ((1 : S) ⊗ₜ[R] b) = b ⊗ₜ[R] (1 : S)
    rfl

omit [Module.Free R B] [Module.Finite R B] in
private theorem flipSource_tmul (s : S) (b : B) :
    flipSource R B S (s ⊗ₜ[R] b) = b ⊗ₜ[R] s := rfl

private def rearrangeSource :
    (D R B S) ⊗[B] M R B ≃ₗ[R] S ⊗[R] M R B := by
  let e := TensorProduct.congr (flipSource R B S).toLinearEquiv (LinearEquiv.refl B (M R B))
  let f := TensorProduct.comm B (B ⊗[R] S) (M R B)
  let g := TensorProduct.AlgebraTensorModule.cancelBaseChange R B B (M R B) S
  exact ((e ≪≫ₗ f ≪≫ₗ g).restrictScalars R).trans (TensorProduct.comm R (M R B) S)

omit [Module.Free R B] [Module.Finite R B] in
private theorem rearrangeSource_tmul (s : S) (b : B) (f : M R B) :
    rearrangeSource R B S ((s ⊗ₜ[R] b) ⊗ₜ[B] f) = s ⊗ₜ[R] (b • f) := by
  simp only [rearrangeSource, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    TensorProduct.congr_tmul, AlgEquiv.toLinearEquiv_apply, flipSource_tmul, LinearEquiv.refl_apply,
    TensorProduct.comm_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]

private def sourceEquivLinear : (D R B S) ⊗[B] M R B ≃ₗ[R] N R B S :=
  (rearrangeSource R B S).trans ((actualFiniteAlgebraDualBaseChange R B S).restrictScalars R)

private theorem sourceEquivLinear_tmul (s : S) (b : B) (f : M R B) :
    sourceEquivLinear R B S ((s ⊗ₜ[R] b) ⊗ₜ[B] f) =
      actualFiniteAlgebraDualBaseChange R B S (s ⊗ₜ[R] (b • f)) := by
  rw [sourceEquivLinear, LinearEquiv.trans_apply, rearrangeSource_tmul,
    LinearEquiv.restrictScalars_apply]

/-- The original base-change linear equivalence is an equivalence
over the actual changed source algebra, with its exact dual action. -/
def actualFiniteAlgebraDualSourceBaseChange : (D R B S) ⊗[B] M R B ≃ₗ[D R B S] N R B S :=
  { (sourceEquivLinear R B S).toAddEquiv with
    map_smul' := by
      intro d x
      change sourceEquivLinear R B S (d • x) = d • sourceEquivLinear R B S x
      induction d using TensorProduct.inductionOn with
      | add d e hd he => simp only [add_smul, map_add, hd, he]
      | tmul t b =>
        induction x using TensorProduct.inductionOn with
        | add x y hx hy => simp only [smul_add, map_add, hx, hy]
        | tmul d f =>
          induction d using TensorProduct.inductionOn with
          | add d e hd he => simp only [TensorProduct.add_tmul, smul_add, map_add, hd, he]
          | tmul s c =>
            change sourceEquivLinear R B S ((t ⊗ₜ[R] b) • ((s ⊗ₜ[R] c) ⊗ₜ[B] f)) =
              (t ⊗ₜ[R] b) • sourceEquivLinear R B S ((s ⊗ₜ[R] c) ⊗ₜ[B] f)
            rw [TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul,
              sourceEquivLinear_tmul, mul_smul, sourceEquivLinear_tmul]
            exact actualFiniteAlgebraDualBaseChange_pure_smul R B S t s b (c • f) }

/-- The actual source-linear finite-dual pullback has the original
evaluation in both source coordinates. -/
theorem actualFiniteAlgebraDualSourceBaseChange_tmul (s : S) (b : B) (f : M R B) :
    actualFiniteAlgebraDualSourceBaseChange R B S ((s ⊗ₜ[R] b) ⊗ₜ[B] f) =
      actualFiniteAlgebraDualBaseChange R B S (s ⊗ₜ[R] (b • f)) :=
  sourceEquivLinear_tmul R B S s b f

/-- The actual source-linear finite-dual comparison carries the
original algebra trace to the actual coefficient-changed trace. -/
theorem actualFiniteAlgebraDualSourceBaseChange_trace :
    actualFiniteAlgebraDualSourceBaseChange R B S
      ((1 : D R B S) ⊗ₜ[B] Algebra.trace R B) = Algebra.trace S (D R B S) := by
  have hTrace (b : B) : Algebra.trace S (D R B S) ((1 : S) ⊗ₜ[R] b) =
      algebraMap R S (Algebra.trace R B b) := by
    rw [Algebra.trace_apply, ← Algebra.baseChange_lmul, LinearMap.trace_baseChange,
      ← Algebra.trace_apply]
  rw [Algebra.TensorProduct.one_def, actualFiniteAlgebraDualSourceBaseChange_tmul, one_smul]
  apply TensorProduct.AlgebraTensorModule.ext
  intro t b
  rw [actualFiniteAlgebraDualBaseChange_tmul, mul_one]
  rw [show (t ⊗ₜ[R] b) = t • ((1 : S) ⊗ₜ[R] b) by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, smul_eq_mul, hTrace]

end WP.AlgebraicGeometry
