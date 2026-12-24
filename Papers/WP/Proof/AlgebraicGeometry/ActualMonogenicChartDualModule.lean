import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicAdjunctionDual
import Mathlib.LinearAlgebra.Dual.BaseChange

/-! The finite dual of an actual monic chart is free of rank one for
its original source action by precomposition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial KaehlerDifferential
open WP.Geometry.HypersurfaceExt

namespace WP.AlgebraicGeometry

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

/-- The actual source algebra acts on its finite dual by precomposition
with source multiplication. -/
def actualFiniteAlgebraDualAction : B →+* Module.End R (Module.Dual R B) where
  toFun a :=
    { toFun := fun l => l.comp (LinearMap.mulLeft R a)
      map_add' := fun l m => by ext x; rfl
      map_smul' := fun z l => by ext x; rfl }
  map_zero' := by
    ext l x
    change l (0 * x) = 0
    rw [zero_mul, map_zero]
  map_one' := by
    ext l x
    change l (1 * x) = l x
    rw [one_mul]
  map_add' a b := by
    ext l x
    change l ((a + b) * x) = l (a * x) + l (b * x)
    rw [add_mul, map_add]
  map_mul' a b := by
    ext l x
    change l ((a * b) * x) = l (b * (a * x))
    rw [mul_left_comm b a, ← mul_assoc]

/-- The source module structure of the actual finite algebra dual. -/
@[instance_reducible]
def actualFiniteAlgebraDualModule : Module B (Module.Dual R B) :=
  Module.compHom (Module.Dual R B) (actualFiniteAlgebraDualAction (R := R) (B := B))

/-- Evaluation reads the literal source multiplication. -/
theorem actualFiniteAlgebraDualModule_smul_apply (a x : B) (l : Module.Dual R B) :
    letI := actualFiniteAlgebraDualModule (R := R) (B := B)
    (a • l) x = l (a * x) := rfl

variable [Nontrivial R] {p : R[X]} (hp : p.Monic) (e : AdjoinRoot p ≃ₐ[R] B)

/-- The actual finite dual of the original chart is a free rank-one
module over the original source algebra. The frame is the original
monic coefficient pairing under its specified presentation. -/
def actualMonogenicChartDualFrame :
    letI := actualFiniteAlgebraDualModule (R := R) (B := B)
    B ≃ₗ[B] Module.Dual R B := by
  let : Module B (Module.Dual R B) := actualFiniteAlgebraDualModule
  let effect := e.symm.toLinearEquiv ≪≫ₗ actualMonogenicDualizingEquiv hp ≪≫ₗ
    Module.Dual.congr e.toLinearEquiv
  refine { effect.toAddEquiv with map_smul' := fun a b => ?_ }
  ext x
  change actualMonogenicDualizingEquiv hp (e.symm (a * b)) (e.symm x) =
    actualMonogenicDualizingEquiv hp (e.symm b) (e.symm (a * x))
  have hab : e.symm (a * b) = e.symm a * e.symm b := map_mul e.symm a b
  have hax : e.symm (a * x) = e.symm a * e.symm x := map_mul e.symm a x
  rw [hab, hax, actualMonogenicDualizingEquiv_mul]

/-- The original frame read on source coefficients is exactly the top
coefficient of the corresponding original monic remainder. -/
theorem actualMonogenicChartDualFrame_apply (a b : B) :
    letI := actualFiniteAlgebraDualModule (R := R) (B := B)
    actualMonogenicChartDualFrame hp e a b =
      actualMonogenicDualizingFunctional hp (e.symm a * e.symm b) :=
  actualMonogenicDualizingEquiv_apply hp _ _

/-- The literal native Ext generator of the given monic presentation
is the relative dual of the original source algebra. -/
def actualMonogenicChartAdjunctionDual :
    letI := actualMonogenicRelativeAdjunctionGround p
    actualMonogenicRelativeAdjunction p ≃ₗ[R] Module.Dual R B :=
  actualMonogenicRelativeAdjunctionDual hp ≪≫ₗ Module.Dual.congr e.toLinearEquiv

/-- On the genuine monic adjunction class the chart identification
agrees exactly with the original finite-dual frame and source action. -/
theorem actualMonogenicChartAdjunctionDual_connecting (a : R[X]) (b : B) :
    letI := actualMonogenicRelativeAdjunctionGround p
    letI := actualFiniteAlgebraDualModule (R := R) (B := B)
    actualMonogenicChartAdjunctionDual hp e
      (connecting (Polynomial R) p Ω[Polynomial R⁄R] hp.isRegular (a • D R (Polynomial R) X)) b =
      actualMonogenicChartDualFrame hp e (e (AdjoinRoot.mk p a)) b := by
  change actualMonogenicRelativeAdjunctionDual hp
      (connecting (Polynomial R) p Ω[Polynomial R⁄R] hp.isRegular (a • D R (Polynomial R) X))
        (e.symm b) = _
  rw [actualMonogenicRelativeAdjunctionDual_connecting, actualMonogenicChartDualFrame_apply,
    AlgEquiv.symm_apply_apply]

end WP.AlgebraicGeometry
