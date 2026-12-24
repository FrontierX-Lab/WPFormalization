import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeRegularBase

/-! Preserving a nonzero smoothing element as a non-zero-divisor on a principal neighbourhood. -/

noncomputable section
set_option autoImplicit false

open Matrix Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

variable {A : Type} [CommRing A]

private theorem regular_away (a r : A) (hr : ∀ b : A, b * a = 0 → r * b = 0) :
    algebraMap A (Localization.Away r) a ∈ nonZeroDivisors (Localization.Away r) := by
  let T := Localization.Away r
  let S := Submonoid.powers r
  let f := algebraMap A T
  apply mem_nonZeroDivisors_iff_right.mpr
  intro b hb
  obtain ⟨⟨x,y⟩,he⟩ := IsLocalization.surj S b
  change b * f y.val = f x at he
  have hx : f (x * a) = 0 := by
    rw [map_mul,← he,mul_right_comm,hb,zero_mul]
  obtain ⟨z,hz⟩ := (IsLocalization.map_eq_zero_iff S T _).mp hx
  have h := congrArg f (hr (z.val * x) ((mul_assoc _ _ _).trans hz))
  rw [map_mul,map_mul,map_zero] at h
  have ht := (IsLocalization.Away.algebraMap_isUnit (S := T) r).mul_right_eq_zero.mp h
  have hu := (IsLocalization.map_units T z).mul_right_eq_zero.mp ht
  exact (IsLocalization.map_units T y).mul_left_eq_zero.mp (he.trans hu)

local instance pointKernel [Algebra ℂ A] (p : A →ₐ[ℂ] ℂ) :
    (RingHom.ker p).IsPrime := RingHom.ker_isPrime p

theorem regular_near [Algebra ℂ A] [Algebra.Smooth ℂ A] (p : A →ₐ[ℂ] ℂ) (a : A)
    (ha : algebraMap A (Localization.AtPrime (RingHom.ker p)) a ≠ 0) :
    ∃ r : A, p r ≠ 0 ∧
      algebraMap A (Localization.Away r) a ∈ nonZeroDivisors (Localization.Away r) := by
  classical
  let _ := Algebra.FiniteType.isNoetherianRing ℂ A
  let I : Ideal A := LinearMap.ker (LinearMap.mul A A a)
  have ih (x : A) : x ∈ I ↔ x * a = 0 := by
    change a * x = 0 ↔ _
    rw [mul_comm]
  let S := (RingHom.ker p).primeCompl
  obtain ⟨s,hs⟩ := Ideal.fg_of_isNoetherianRing I
  have hh (t : ↥s) : ∃ r : S, r.val * t.val = 0 := by
    have hm : t.val ∈ I := hs ▸ Submodule.subset_span t.property
    exact (IsLocalization.map_eq_zero_iff S _ _).mp
      ((point_zero p ((ih _).mp hm)).resolve_right ha)
  choose r hr using hh
  let q := ∏ t : ↥s, r t
  refine ⟨q.val,q.property,regular_away a q.val ?_⟩
  intro b hb
  have hm := (ih b).mpr hb
  clear hb
  rw [← hs] at hm
  induction hm using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨u,hu⟩ := Finset.dvd_prod_of_mem r (Finset.mem_univ (⟨t,ht⟩ : ↥s))
    change q = _ at hu
    rw [hu,Submonoid.coe_mul,mul_right_comm,hr ⟨t,ht⟩,zero_mul]
  | zero => rw [mul_zero]
  | add b c _ _ h₁ h₂ => rw [mul_add,h₁,h₂,add_zero]
  | smul b c _ h => rw [smul_eq_mul,mul_left_comm,h,mul_zero]

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
