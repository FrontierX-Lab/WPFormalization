import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeConormal

/-! The actual dualizing transition on the singular locus has square one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct KaehlerDifferential
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.GRR

variable {R C D B : Type} [CommRing R] [CommRing C] [CommRing D] [CommRing B]
  [Algebra R B] (c : ActualAffineRelativeNodeChartMaps R C B)

local notation "J" => singular c

theorem logDiff_add (u v : B) : logDiff c (u + v) = logDiff c u + logDiff c v := by
  simp only [logDiff,map_add]

theorem logDiff_mul (u v : B) :
    logDiff c (u * v) = u * logDiff c v + v * logDiff c u := by
  simp only [logDiff,Derivation.leibniz,map_add,map_smul,smul_eq_mul]

theorem logDiff_mem (u : B) : logDiff c u ∈ (J) := by
  rw [← fundamental_range]
  exact ⟨_,rfl⟩

private theorem logDiff_twice_axis (u z t : B) (hz : z ∈ (J)) (he : logDiff c z = t * z)
    (ht : t ^ 2 = 1) : logDiff c (logDiff c (u * z)) - u * z ∈ (J) ^ 2 := by
  have hh : logDiff c (logDiff c (u * z)) - u * z =
      ((u * logDiff c t + 2 * t * logDiff c u) + logDiff c (logDiff c u)) * z := by
    rw [logDiff_mul,he,logDiff_add,logDiff_mul,logDiff_mul,logDiff_mul,he]
    linear_combination u * z * ht
  rw [hh,pow_two]
  exact Ideal.mul_mem_mul ((J).add_mem ((J).add_mem ((J).mul_mem_left u (logDiff_mem c t))
    ((J).mul_mem_left _ (logDiff_mem c u))) (logDiff_mem c _)) hz

theorem logDiff_twice {z : B} (hz : z ∈ (J)) :
    logDiff c (logDiff c z) - z ∈ (J) ^ 2 := by
  obtain ⟨u,v,rfl⟩ := Ideal.mem_span_pair.mp hz
  rw [logDiff_add,logDiff_add,add_sub_add_comm]
  exact ((J) ^ 2 : Ideal B).add_mem
    (logDiff_twice_axis c u _ 1 (leftBranch c).property
      (by rw [one_mul,(logDiff_axes c).1]) (one_pow _))
    (logDiff_twice_axis c v _ (-1) (rightBranch c).property
      (by rw [neg_one_mul,(logDiff_axes c).2]) (by simp))

variable (d : ActualAffineRelativeNodeChartMaps R D B)
local notation "w" => (c.frameUnit d : B)

theorem logDiff_change (u : B) : logDiff d u = w * logDiff c u :=
  actualAffineNodeDifferentialFrame_changeFrame c d _

theorem sign_square_mem (ha : c.smoothing ∈ nonZeroDivisors C) : w ^ 2 - 1 ∈ (J) := by
  have h := logDiff_twice d (z := x c) (by rw [← singular_eq c d]; exact (leftBranch c).property)
  rw [← singular_eq c d,logDiff_change c d,logDiff_change c d,logDiff_mul,(logDiff_axes c).1,
    (logDiff_axes c).1] at h
  have hh : (w ^ 2 - 1 + w * logDiff c w) * x c + 0 * y c ∈ (J) ^ 2 := by
    convert h using 1
    ring
  exact ((J).add_mem_iff_left ((J).mul_mem_left w (logDiff_mem c w))).mp
    (mixed_coeff c ha _ _ hh).1

theorem sign_square (ha : c.smoothing ∈ nonZeroDivisors C) :
    Ideal.Quotient.mk (J) w ^ 2 = 1 := by
  simpa only [map_sub,map_pow,map_one,sub_eq_zero] using
    (Ideal.Quotient.eq_zero_iff_mem.mpr (sign_square_mem c d ha))

end WP.AlgebraicGeometry.UniversalSmoothing.GRR
