import Papers.WP.Proof.AlgebraicGeometry.ActualPencilMonicInfinitesimalTrace

/-! Recovering a change of basis from trace contractions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

local notation "L" => Algebra.lmul R B
local notation "tr" => LinearMap.trace R B
local notation "τ" => Algebra.traceForm R B

def contract (c : B →ₗ[R] B →ₗ[R] B) : B →ₗ[R] Dual R B :=
  LinearMap.mk₂ R (fun x y => tr (c x * L y))
    (by intros; rw [map_add, add_mul, map_add])
    (by intros; rw [map_smul, smul_mul_assoc, map_smul])
    (by intros; rw [map_add, mul_add, map_add])
    (by intros; rw [map_smul, mul_smul_comm, map_smul])

theorem contract_apply (c : B →ₗ[R] B →ₗ[R] B) (x y : B) :
    contract c x y = tr (c x * L y) := rfl

theorem contract_coboundary (f : Module.End R B) (x : B) :
    contract (coboundary f) x = τ (f x) := by
  have he : coboundary f x = L x * f + L (f x) - f * L x := by ext; rfl
  ext y
  rw [contract_apply, he, sub_mul, add_mul, map_sub, map_add, Algebra.traceForm_apply,
    Algebra.trace_apply, map_mul L, LinearMap.trace_mul_cycle R (L x) f,
    ← map_mul L y x, mul_comm y x, map_mul L x y, LinearMap.trace_mul_comm R (L x * L y),
    mul_assoc f]
  abel

theorem delta_injective (hi : Function.Injective τ) : Function.Injective (delta R B) := by
  intro f g h
  apply Subtype.ext
  ext x
  apply hi
  rw [← contract_coboundary, ← contract_coboundary]
  exact congrArg (fun c => contract c x) (congrArg Subtype.val h)

theorem cycle_trace (c : cycles R B) (x y z : B) :
    contract c.val (x * y) z + τ (c.val x y) z =
      contract c.val x (y * z) + contract c.val y (x * z) := by
  have he : c.val (x * y) + L (c.val x y) = c.val x * L y + L x * c.val y := by
    ext a
    exact c.property.2.2 x y a
  rw [contract_apply, contract_apply, contract_apply, Algebra.traceForm_apply,
    Algebra.trace_apply, map_mul L, ← map_add, ← add_mul, he, add_mul, map_add,
    mul_assoc, ← map_mul L, LinearMap.trace_mul_cycle R (L x) (c.val y),
    ← map_mul L z x, mul_comm z x, LinearMap.trace_mul_comm R (L (x * z))]

theorem solve (hi : Function.Injective τ) (c : cycles R B) (f : Module.End R B)
    (d : R) (h : ∀ x, τ (f x) = d • contract c.val x) :
    f 1 = 0 ∧ coboundary f = d • c.val := by
  constructor
  · apply hi
    have he : c.val 1 = 0 := by ext a; exact c.property.1 a
    ext a
    rw [h, LinearMap.smul_apply, contract_apply, he, zero_mul, map_zero, smul_zero, map_zero]
    rfl
  ext x y
  apply hi
  ext z
  have he (u v : B) : τ (f u) v = d * contract c.val u v := by rw [h]; rfl
  rw [coboundary_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    map_sub, map_add, LinearMap.sub_apply,
    LinearMap.add_apply, map_smul, LinearMap.smul_apply, he]
  have hv (a b : B) : τ (a * b) z = τ a (b * z) := by
    rw [Algebra.traceForm_apply, Algebra.traceForm_apply, mul_assoc]
  rw [mul_comm x (f y), hv, hv, he, he, smul_eq_mul,
    show τ (c.val x y) z = _ from eq_sub_iff_add_eq.mpr
      ((add_comm _ _).trans (cycle_trace c x y z))]
  ring

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
