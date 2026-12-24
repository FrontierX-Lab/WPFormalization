import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeBranchComparison

/-! The product of the two axes governs the quadratic term of the smoothing parameter. -/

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

def parameter : B :=
  c.coordinate (algebraMap C (NodeTensor.CoordinateRing C c.smoothing) c.smoothing)

theorem axes_product : X₁ * X₂ = parameter c := by
  rw [x,y,← map_mul,actualNodeOrderedCoordinate_zero,actualNodeOrderedCoordinate_one]
  exact congrArg c.coordinate (NodeTensor.coordinate_relation C c.smoothing)

theorem signed_det (ha : c.smoothing ∈ nonZeroDivisors C) (u v s t : B)
    (hx : u * X₁ + v * X₂ = x d) (hy : s * X₁ + t * X₂ = y d) :
    u * t + v * s - w * (u * t - v * s) ∈ (J) := by
  obtain ⟨hu,hv,_,_⟩ := branch_constraints c d ha u v s t hx hy
  convert (J).add_mem ((J).mul_mem_left t hu) ((J).mul_mem_left s hv) using 1
  ring

theorem smoothing_quadratic (ha : c.smoothing ∈ nonZeroDivisors C) (φ : ℂ →+* B)
    (u v s t : B) (hx : u * X₁ + v * X₂ = x d) (hy : s * X₁ + t * X₂ = y d) :
    parameter d - w * (u * t - v * s) * parameter c ∈ (J) ^ 3 := by
  obtain ⟨hu,hv,hs,ht⟩ := branch_constraints c d ha u v s t hx hy
  have inv : φ (2⁻¹) * 2 = 1 := by
    have hh := congrArg φ (inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0))
    simpa only [map_mul,map_one,map_ofNat] using hh
  have hus : u * s ∈ (J) := by
    convert (J).mul_mem_left (φ (2⁻¹))
      ((J).sub_mem ((J).mul_mem_left s hu) ((J).mul_mem_left u hs)) using 1
    linear_combination -u * s * inv
  have hvt : v * t ∈ (J) := by
    convert (J).mul_mem_left (φ (2⁻¹))
      ((J).sub_mem ((J).mul_mem_left t hv) ((J).mul_mem_left v ht)) using 1
    linear_combination -v * t * inv
  have hX : X₁ ∈ (J) := (leftBranch c).property
  have hY : X₂ ∈ (J) := (rightBranch c).property
  have hq := signed_det c d ha u v s t hx hy
  rw [← axes_product,← axes_product,← hx,← hy,pow_succ,pow_two]
  let I := ((J) * (J) * (J) : Ideal B)
  convert I.add_mem (I.add_mem (Ideal.mul_mem_mul (Ideal.mul_mem_mul hus hX) hX)
    (Ideal.mul_mem_mul (Ideal.mul_mem_mul hvt hY) hY))
    (Ideal.mul_mem_mul (Ideal.mul_mem_mul hq hX) hY) using 1
  ring

end WP.AlgebraicGeometry.UniversalSmoothing.GRR
