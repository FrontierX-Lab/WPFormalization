import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! Clear denominators in the actual tensor localization of a module. -/

noncomputable section
set_option autoImplicit false

open TensorProduct
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry

universe u v
variable {D K : Type u} [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
variable {X Y : Type v} [AddCommGroup X] [AddCommGroup Y] [Module D X] [Module D Y]

private abbrev u (M : Type v) [AddCommGroup M] [Module D M] :=
  TensorProduct.mk D K M 1

/-- A vector killed in the fraction-field tensor product is killed by a
nonzero coefficient in the original domain. -/
theorem actualFractionTensor_exists_smul_eq_zero {x : X}
    (hx : (1 : K) ⊗ₜ[D] x = 0) : ∃ a : D, a ≠ 0 ∧ a • x = 0 := by
  have h : u (D := D) (K := K) X x = u (D := D) (K := K) X 0 := by
    simpa only [u, mk_apply, tmul_zero] using hx
  obtain ⟨a,ha⟩ := (IsLocalizedModule.eq_iff_exists D⁰ (u (D := D) (K := K) X)).mp h
  change (a : D) • x = (a : D) • (0 : X) at ha
  exact ⟨a, mem_nonZeroDivisors_iff_ne_zero.mp a.prop, ha.trans (smul_zero _)⟩

/-- A boundary in the fraction-field tensor product gives an original
boundary after multiplication by a nonzero denominator. -/
theorem actualFractionTensor_exists_smul_boundary (f : X →ₗ[D] Y) (y : Y)
    (x : K ⊗[D] X) (hx : f.lTensor K x = (1 : K) ⊗ₜ[D] y) :
    ∃ a : D, a ≠ 0 ∧ ∃ z : X, f z = a • y := by
  let uX := u (D := D) (K := K) X
  let uY := u (D := D) (K := K) Y
  obtain ⟨⟨z,a⟩,hz⟩ := IsLocalizedModule.surj D⁰ uX x
  have he : uY (f z) = uY ((a : D) • y) := calc
    _ = f.lTensor K (uX z) := rfl
    _ = f.lTensor K ((a : D) • x) := congrArg (f.lTensor K) hz.symm
    _ = _ := by rw [map_smul, hx, map_smul]; rfl
  obtain ⟨b,hb⟩ := (IsLocalizedModule.eq_iff_exists D⁰ uY).mp he
  refine ⟨(b : D) * a, mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp b.prop)
    (mem_nonZeroDivisors_iff_ne_zero.mp a.prop), (b : D) • z, ?_⟩
  rw [map_smul, mul_smul]
  exact hb

end WP.AlgebraicGeometry
