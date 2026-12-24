import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodeSign

/-! Actual branch expansions and their constraints on the singular locus. -/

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

theorem branches_span :
    ∃ u v s t : B, u * X₁ + v * X₂ = x d ∧ s * X₁ + t * X₂ = y d := by
  obtain ⟨u,v,h⟩ := Ideal.mem_span_pair.mp (show x d ∈ (J) by
    rw [singular_eq c d]; exact (leftBranch d).property)
  obtain ⟨s,t,k⟩ := Ideal.mem_span_pair.mp (show y d ∈ (J) by
    rw [singular_eq c d]; exact (rightBranch d).property)
  exact ⟨u,v,s,t,h,k⟩

private theorem constraint (ha : c.smoothing ∈ nonZeroDivisors C) (u v z e : B)
    (hz : u * X₁ + v * X₂ = z) (he : logDiff d z = e * z) :
    (e - w) * u ∈ (J) ∧ (e + w) * v ∈ (J) := by
  rw [← hz,logDiff_change c d,logDiff_add,logDiff_mul,logDiff_mul,
    (logDiff_axes c).1,(logDiff_axes c).2] at he
  apply mixed_coeff c ha
  have hh : (e - w) * u * X₁ + (e + w) * v * X₂ =
      w * (X₁ * logDiff c u + X₂ * logDiff c v) := by
    linear_combination -he
  rw [hh,pow_two]
  exact ((J) * (J) : Ideal B).mul_mem_left _ (((J) * (J) : Ideal B).add_mem
    (Ideal.mul_mem_mul (leftBranch c).property (logDiff_mem c u))
    (Ideal.mul_mem_mul (rightBranch c).property (logDiff_mem c v)))

theorem branch_constraints (ha : c.smoothing ∈ nonZeroDivisors C) (u v s t : B)
    (hx : u * X₁ + v * X₂ = x d) (hy : s * X₁ + t * X₂ = y d) :
    (1 - w) * u ∈ (J) ∧ (1 + w) * v ∈ (J) ∧
      (-1 - w) * s ∈ (J) ∧ (-1 + w) * t ∈ (J) :=
  have h := constraint c d ha u v _ 1 hx (by rw [one_mul,(logDiff_axes d).1])
  ⟨h.1,h.2,constraint c d ha s t _ (-1) hy (by rw [neg_one_mul,(logDiff_axes d).2])⟩

theorem branch_inverse (ha : c.smoothing ∈ nonZeroDivisors C) (u v s t : B)
    (hx : u * X₁ + v * X₂ = x d) (hy : s * X₁ + t * X₂ = y d) :
    ∃ a b m n : B, a * u + b * s - 1 ∈ (J) ∧ a * v + b * t ∈ (J) ∧
      m * u + n * s ∈ (J) ∧ m * v + n * t - 1 ∈ (J) := by
  obtain ⟨a,b,m,n,h,k⟩ := branches_span d c
  rw [← hx,← hy] at h k
  have hh : (a * u + b * s - 1) * X₁ + (a * v + b * t) * X₂ = 0 := by
    linear_combination h
  have hl := mixed_coeff c ha (a * u + b * s - 1) (a * v + b * t) (by
    rw [hh]; exact Ideal.zero_mem _)
  refine ⟨a,b,m,n,hl.1,hl.2,?_⟩
  have hh : (m * u + n * s) * X₁ + (m * v + n * t - 1) * X₂ = 0 := by
    linear_combination k
  exact mixed_coeff c ha _ _ (by rw [hh]; exact Ideal.zero_mem _)

end WP.AlgebraicGeometry.UniversalSmoothing.GRR
