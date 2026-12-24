import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeBranchTransition

/-! The two conormal lines on each complex fibre are intrinsic up to interchange. -/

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

theorem branch_order (ha : c.smoothing ∈ nonZeroDivisors C)
    (p : B →+* ℂ) (hp : (J) ≤ RingHom.ker p)
    (u v s t : B) (hx : u * X₁ + v * X₂ = x d) (hy : s * X₁ + t * X₂ = y d) :
    (p w = 1 ∧ p u ≠ 0 ∧ p v = 0 ∧ p s = 0 ∧ p t ≠ 0) ∨
    (p w = -1 ∧ p u = 0 ∧ p v ≠ 0 ∧ p s ≠ 0 ∧ p t = 0) := by
  obtain ⟨hu,hv,hs,ht⟩ := branch_constraints c d ha u v s t hx hy
  obtain ⟨a,b,m,n,h₁,_,_,h₂⟩ := branch_inverse c d ha u v s t hx hy
  have H (z : B) (hz : z ∈ (J)) : p z = 0 := hp hz
  replace hu := H _ hu
  replace hv := H _ hv
  replace hs := H _ hs
  replace ht := H _ ht
  replace h₁ := H _ h₁
  replace h₂ := H _ h₂
  have h := H _ (sign_square_mem c d ha)
  simp only [map_sub,map_add,map_neg,map_mul,map_one,map_pow,sub_eq_zero] at hu hv hs ht h₁ h₂ h
  rcases sq_eq_one_iff.mp h with e|e
  · rw [e] at hv hs
    have v₀ := (mul_eq_zero.mp hv).resolve_left (by norm_num)
    have s₀ := (mul_eq_zero.mp hs).resolve_left (by norm_num)
    refine Or.inl ⟨e,?_,v₀,s₀,?_⟩
    · intro u₀
      simp [s₀,u₀] at h₁
    · intro t₀
      simp [v₀,t₀] at h₂
  rw [e] at hu ht
  have u₀ := (mul_eq_zero.mp hu).resolve_left (by norm_num)
  have t₀ := (mul_eq_zero.mp ht).resolve_left (by norm_num)
  refine Or.inr ⟨e,u₀,?_,?_,t₀⟩
  · intro v₀
    simp [v₀,t₀] at h₂
  · intro s₀
    simp [u₀,s₀] at h₁

theorem ordered_axes (ha : c.smoothing ∈ nonZeroDivisors C)
    (p : B →+* ℂ) (hp : (J) ≤ RingHom.ker p) :
    ∃ u v s t : B, u * X₁ + v * X₂ = x d ∧ s * X₁ + t * X₂ = y d ∧
      ((p w = 1 ∧ p u ≠ 0 ∧ p v = 0 ∧ p s = 0 ∧ p t ≠ 0) ∨
       (p w = -1 ∧ p u = 0 ∧ p v ≠ 0 ∧ p s ≠ 0 ∧ p t = 0)) := by
  obtain ⟨u,v,s,t,hx,hy⟩ := branches_span c d
  exact ⟨u,v,s,t,hx,hy,branch_order c d ha p hp u v s t hx hy⟩

end WP.AlgebraicGeometry.UniversalSmoothing.GRR
