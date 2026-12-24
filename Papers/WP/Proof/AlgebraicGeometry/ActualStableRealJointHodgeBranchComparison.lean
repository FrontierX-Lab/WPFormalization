import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeBranchCotangent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeBranchOrder

/-! Change of charts for the relative two-branch resolution. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct KaehlerDifferential
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.GRR

variable {R C D B : Type} [CommRing R] [CommRing C] [CommRing D] [CommRing B]
  [Algebra R B] (c : ActualAffineRelativeNodeChartMaps R C B)

variable (d : ActualAffineRelativeNodeChartMaps R D B)

local notation "J" => singular c
local notation "w" => (c.frameUnit d : B)
local notation "X₁" => x c
local notation "X₂" => y c

def branchMatrix (u v s t : B) : B × B →ₗ[B] B × B where
  toFun z := (z.1 * u + z.2 * s,z.1 * v + z.2 * t)
  map_add' x y := by ext <;> simp [add_mul] <;> ring
  map_smul' r z := by ext <;> simp [mul_add,mul_assoc]

theorem branch_comparison (u v s t : B)
    (hx : u * X₁ + v * X₂ = x d) (hy : s * X₁ + t * X₂ = y d) :
    (∀ z, branchMid c (branchMatrix u v s t z) = branchMid d z) ∧
    (∀ r, branchMatrix u v s t (branchTop d r) = branchTop c ((u * t - v * s) * r)) := by
  constructor
  · intro z
    simp only [branchMid,branchMatrix,LinearMap.coe_mk,AddHom.coe_mk,← hx,← hy]
    ring
  intro r
  apply Prod.ext <;>
    simp only [branchTop,branchMatrix,LinearMap.coe_mk,AddHom.coe_mk,← hx,← hy] <;> ring

theorem branch_comparison_forms (ha : c.smoothing ∈ nonZeroDivisors C) (u v s t : B)
    (hx : u * X₁ + v * X₂ = x d) (hy : s * X₁ + t * X₂ = y d) (z : B × B) :
    branchForms c (branchMatrix u v s t z) = w • branchForms d z := by
  apply chart_injective c ha
  rw [map_smul,smul_eq_mul,← actualAffineNodeDifferentialFrame_changeFrame,
    branch_forms_frame,branch_forms_frame]
  exact (branch_comparison c d u v s t hx hy).1 z

theorem branch_determinant (ha : c.smoothing ∈ nonZeroDivisors C)
    (p : B →+* ℂ) (hp : (J) ≤ RingHom.ker p)
    (u v s t : B) (hx : u * X₁ + v * X₂ = x d) (hy : s * X₁ + t * X₂ = y d) :
    p (u * t - v * s) ≠ 0 ∧ p (w * (u * t - v * s)) = p (u * t + v * s) := by
  rcases branch_order c d ha p hp u v s t hx hy with
    ⟨hw,hu,hv,hs,ht⟩ | ⟨hw,hu,hv,hs,ht⟩ <;> simp [hw,hu,hv,hs,ht]

end WP.AlgebraicGeometry.UniversalSmoothing.GRR
