import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeBranchSmoothing

/-! The smoothing change on the nodal locus is a unit with the branch sign removed. -/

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

theorem branch_det_unit (ha : c.smoothing ∈ nonZeroDivisors C) (u v s t : B)
    (hx : u * X₁ + v * X₂ = x d) (hy : s * X₁ + t * X₂ = y d) :
    IsUnit (Ideal.Quotient.mk (J) (u * t - v * s)) := by
  obtain ⟨a,b,m,n,h₁,h₂,_,h₄⟩ := branch_inverse c d ha u v s t hx hy
  have hh : (u * t - v * s) * (a * n - b * m) - 1 ∈ (J) := by
    convert (J).add_mem ((J).sub_mem ((J).mul_mem_left (m * v + n * t) h₁)
      ((J).mul_mem_left (m * u + n * s) h₂)) h₄ using 1
    ring
  have e : Ideal.Quotient.mk (J) (u * t - v * s) * Ideal.Quotient.mk (J) (a * n - b * m) =
      1 := by
    simpa only [map_sub,map_mul,map_one,sub_eq_zero] using
      (Ideal.Quotient.eq_zero_iff_mem.mpr hh)
  exact ⟨⟨_,_,e,(mul_comm _ _).trans e⟩,rfl⟩

theorem normal_change (ha : c.smoothing ∈ nonZeroDivisors C) (φ : ℂ →+* B) :
    ∃ u v s t : B, u * X₁ + v * X₂ = x d ∧ s * X₁ + t * X₂ = y d ∧
      IsUnit (Ideal.Quotient.mk (J) (u * t + v * s)) ∧
      parameter d - (u * t + v * s) * parameter c ∈ (J) ^ 3 := by
  obtain ⟨u,v,s,t,hx,hy⟩ := branches_span c d
  have h := signed_det c d ha u v s t hx hy
  refine ⟨u,v,s,t,hx,hy,?_,?_⟩
  · rw [Ideal.Quotient.eq.mpr h,map_mul]
    exact ((c.frameUnit d).isUnit.map _).mul (branch_det_unit c d ha u v s t hx hy)
  have he : (u * t + v * s - w * (u * t - v * s)) * parameter c ∈ (J) ^ 3 := by
    rw [← axes_product,← mul_assoc,pow_succ,pow_two]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul h (leftBranch c).property) (rightBranch c).property
  convert ((J) ^ 3 : Ideal B).sub_mem (smoothing_quadratic c d ha φ u v s t hx hy) he using 1
  ring

end WP.AlgebraicGeometry.UniversalSmoothing.GRR
