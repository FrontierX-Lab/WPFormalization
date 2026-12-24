import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeTraceNine
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! The homogeneous ninth exterior degree of the actual Hodge trace. -/

noncomputable section
set_option autoImplicit false

open Matrix Filter ExteriorAlgebra
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {u : V}

private theorem degree_unit (i j : Fin 4) :
    (1 : Mat V) i j ∈ ⋀[ℂ]^0 (V →L[ℂ] ℂ) := by
  rw [Matrix.one_apply, exteriorPower, pow_zero]
  split
  · exact Submodule.mem_one.mpr ⟨1,map_one _⟩
  · exact Submodule.zero_mem _

theorem wedge_degree (l : List (Gauge u)) (i j : Fin 4) :
    wedge l i j ∈ ⋀[ℂ]^l.length (V →L[ℂ] ℂ) := by
  induction l generalizing i with
  | nil => exact degree_unit i j
  | cons g l ih =>
    rw [wedge, List.length_cons, Matrix.mul_apply, exteriorPower, pow_succ']
    exact Submodule.sum_mem _ fun k _ => Submodule.mul_mem_mul
      (show g.diff i k ∈ LinearMap.range (ExteriorAlgebra.ι ℂ) from ⟨_,rfl⟩) (ih k)

theorem undo_degree (l : List (Gauge u)) (i j : Fin 4) :
    undo l i j ∈ ⋀[ℂ]^0 (V →L[ℂ] ℂ) := by
  induction l generalizing j with
  | nil => exact degree_unit i j
  | cons g l ih =>
    rw [undo, Matrix.mul_apply]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hx : g.back k j ∈ (1 : Submodule ℂ (Forms V)) := Submodule.mem_one.mpr ⟨_,rfl⟩
    simpa only [mul_one] using Submodule.mul_mem_mul (ih k) hx

theorem cup_degree (l : List (Gauge u)) :
    cup l ∈ ⋀[ℂ]^l.length (V →L[ℂ] ℂ) := by
  rw [cup, Matrix.trace]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h := Submodule.mul_mem_mul (wedge_degree l i j) (undo_degree l j i)
  simpa only [exteriorPower,pow_zero,mul_one] using h

variable {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ : Patch u}
    (f₁ : Arrow x₀ x₁) (f₂ : Arrow x₁ x₂) (f₃ : Arrow x₂ x₃)
    (f₄ : Arrow x₃ x₄) (f₅ : Arrow x₄ x₅) (f₆ : Arrow x₅ x₆)
    (f₇ : Arrow x₆ x₇) (f₈ : Arrow x₇ x₈) (f₉ : Arrow x₈ x₉)


/-- The actual nine-fold trace takes values in the ninth exterior power. -/
def ninth : ⋀[ℂ]^9 (V →L[ℂ] ℂ) :=
  ⟨traceNine f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉,
    cup_degree [f₁.gauge,f₂.gauge,f₃.gauge,f₄.gauge,f₅.gauge,f₆.gauge,
      f₇.gauge,f₈.gauge,f₉.gauge]⟩

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
