import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeAdjunctionComparison
import Mathlib.Tactic.LinearCombination

/-! The two branch coordinates form a Koszul pair in an actual smoothing xy = a. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.GRR

variable {R : Type} [CommRing R] {a : R}

private theorem split_origin (p : R[X][Y]) (hp : constantCoeff (constantCoeff p) = 0) :
    ∃ r s, p = innerX R * r + outerY R * s := by
  obtain ⟨r, hr⟩ := (X_dvd_iff (f := constantCoeff p)).mpr hp
  have hd : (X : R[X][Y]) ∣ p - C (constantCoeff p) := by
    apply X_dvd_iff.mpr
    change constantCoeff (p - C (constantCoeff p)) = 0
    simp
  obtain ⟨s, hs⟩ := hd
  refine ⟨C r,s,?_⟩
  unfold outerY
  rw [← hs,hr,map_mul]
  unfold innerX
  abel

private theorem plane_syzygy (p q : R[X][Y]) (h : p * innerX R = q * outerY R) :
    ∃ r, r * outerY R = p ∧ r * innerX R = q := by
  have hp : constantCoeff p * X = 0 := by
    simpa [innerX,outerY] using congrArg constantCoeff h
  have hv : constantCoeff p = 0 := isRegular_X.right (hp.trans (zero_mul _).symm)
  obtain ⟨r,hr⟩ := (X_dvd_iff (f := p)).mpr hv
  have hr' : r * outerY R = p := (mul_comm _ _).trans hr.symm
  refine ⟨r,hr',isRegular_X.right ?_⟩
  change r * innerX R * outerY R = q * outerY R
  rw [mul_right_comm,hr',h]

abbrev N (R : Type) [CommRing R] (a : R) := NodeTensor.CoordinateRing R a

/-- This is the syzygy of the actual differential coefficients x and -y. -/
theorem coordinates_exact (ha : a ∈ nonZeroDivisors R) (u v : N R a)
    (h : u * actualNodeOrderedCoordinate R a 0 = v * actualNodeOrderedCoordinate R a 1) :
    ∃ w, w * actualNodeOrderedCoordinate R a 1 = u ∧ w * actualNodeOrderedCoordinate R a 0 = v := by
  rw [actualNodeOrderedCoordinate_zero,actualNodeOrderedCoordinate_one] at h ⊢
  let I := NodeTensor.equationIdeal R a
  let E := NodeTensor.equation R a
  let π := Ideal.Quotient.mk I
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective v
  have he : π (p * innerX R - q * outerY R) = 0 := by
    rw [map_sub,map_mul,map_mul,sub_eq_zero]
    exact h
  obtain ⟨r,hr⟩ : ∃ r, p * innerX R - q * outerY R = E * r :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  have hc : constantCoeff (constantCoeff r) = 0 := by
    apply mem_nonZeroDivisors_iff_left.mp ha
    simpa [innerX,outerY,E,NodeTensor.equation] using
      congrArg (fun b => constantCoeff (constantCoeff b)) hr.symm
  obtain ⟨s,t,rfl⟩ := split_origin r hc
  have hp : (p - E * s) * innerX R = (q + E * t) * outerY R := by
    linear_combination hr
  obtain ⟨w,hw,hv⟩ := plane_syzygy _ _ hp
  have hz : π E = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  refine ⟨π w,?_,?_⟩
  · change π w * π (outerY R) = π p
    rw [← map_mul,hw,map_sub,map_mul,hz,zero_mul,sub_zero]
  · change π w * π (innerX R) = π q
    rw [← map_mul,hv,map_add,map_mul,hz,zero_mul,add_zero]

end WP.AlgebraicGeometry.UniversalSmoothing.GRR
