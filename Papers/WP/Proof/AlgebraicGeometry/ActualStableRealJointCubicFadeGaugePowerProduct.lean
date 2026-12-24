import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeGaugePowerSample

/-! Differentiate the moment power before removing an exact angular summand. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory ContinuousAlternatingMap
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree Polynomial
variable {d : ℕ}
local notation "E" => RealModel d

theorem df_moment_product {m G : E → ℝ} {x : E}
    (hm : DifferentiableAt ℝ m x) (hG : DifferentiableAt ℝ G x) (h : ℕ) :
    df (fun y => (-m y) ^ h * G y) x =
      (-m x) ^ h • df G x - ((h : ℝ) * (-m x) ^ (h - 1) * G x) • df m x := by
  have he := ((hm.hasFDerivAt.neg.pow h).mul hG.hasFDerivAt).fderiv
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply]
  change fderiv ℝ ((fun y => (-m) y ^ h) * G) x (v 0) = _
  rw [he]
  change _ = (-m x) ^ h • fderiv ℝ G x (v 0) -
    ((h : ℝ) * (-m x) ^ (h - 1) * G x) • fderiv ℝ m x (v 0)
  simp only [nsmul_eq_mul, _root_.add_apply, _root_.smul_apply, _root_.neg_apply,
    Pi.neg_apply, smul_eq_mul]
  ring

def shiftFactor (j : ℕ) : ℝ := ((j : ℝ) + 1) * j / 2

def shiftSlope (Q T : Alt d 2) (η : Alt d 1) (ξ : E →L[ℝ] ℝ) (m : ℝ) : ℝ :=
  ∑ j ∈ Finset.range d, shiftFactor j * ((j - 1 : ℕ) : ℝ) * (-m) ^ (j - 2) *
    bendCoeff Q T η ξ j

theorem bendLinear_shift_product (Q T : Alt d 2) (ξ : E →L[ℝ] ℝ) {m G : E → ℝ} {x : E}
    (hm : DifferentiableAt ℝ m x) (hG : DifferentiableAt ℝ G x) :
    bendLinear (Q - m x • T) (df G x) ξ T =
      (∑ j ∈ Finset.range d, shiftFactor j *
        bendCoeff Q T (df (fun y => (-m y) ^ (j - 1) * G y) x) ξ j) +
      G x * shiftSlope Q T (df m x) ξ (m x) := by
  rw [← bendCoeff_one, sub_eq_add_neg, ← neg_smul, bendCoeff_shift_one,
    shiftSlope, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [df_moment_product hm hG, bendCoeff_angle_sub, Nat.sub_sub]
  unfold shiftFactor
  ring

theorem bendLinear_remove_product (Q T : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ)
    {m G : E → ℝ} {x : E} (hm : DifferentiableAt ℝ m x) (hG : DifferentiableAt ℝ G x) :
    bendLinear (Q - m x • T) θ ξ T -
        (bendLinear (Q - m x • T) (θ - df G x) ξ T +
          G x * shiftSlope Q T (df m x) ξ (m x)) =
      ∑ j ∈ Finset.range d, shiftFactor j *
        bendCoeff Q T (df (fun y => (-m y) ^ (j - 1) * G y) x) ξ j := by
  have hs := bendCoeff_angle_sub (Q - m x • T) T θ (df G x) ξ 1 1 1
  simp only [one_smul, one_mul, bendCoeff_one] at hs
  rw [hs, bendLinear_shift_product Q T ξ hm hG]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
