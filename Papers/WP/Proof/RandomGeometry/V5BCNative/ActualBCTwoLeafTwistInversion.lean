import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafLengthTraceMeasure
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! The two physical traces give an explicit inverse twist branch on
the original BC angle cell. The scalar twist derivative has unit size. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.V5.Brownian.BC.FiniteForestGeometry

/-- The coefficient of the crossing trace at fixed shifted cuff trace. -/
def bcTwistTraceScale (X : ℝ) : ℝ := (X - 4) / (2 * X)

/-- The hyperbolic cosine argument for the signed original crossing branch. -/
def bcTwistTraceArgument (z : ℝ × ℝ) : ℝ := bcTwistTraceScale z.1 * z.2 - 1

/-- The literal physical cuff length and signed inverse crossing trace. -/
def bcTraceLengthTwist (z : ℝ × ℝ) : ℝ × ℝ :=
  (2 * Real.arcosh ((z.1 - 2) / 2), -Real.arcosh (bcTwistTraceArgument z))

/-- The original strict two-angle cell in length and signed twist. -/
def bcTwoLeafLengthTwist (p : ℝ × ℝ) : ℝ × ℝ :=
  bcTraceLengthTwist (bcTwoLeafTracePair (bcAngleLogLambdaRatios p))

private theorem bc_trace_twist_scale_pos (X : ℝ) (hX : 4 < X) : 0 < bcTwistTraceScale X :=
  div_pos (sub_pos.mpr hX) (mul_pos zero_lt_two (by linarith))

private theorem bc_twist_argument_readout (p : ℝ × ℝ) :
    let x := Real.exp p.1
    let y := Real.exp p.2
    bcTwistTraceArgument (bcTwoLeafTracePair p) = 1 + (1+x-y)^2 / (2*y) := by
  intro x y
  have hx : 0 < x := Real.exp_pos _
  have hy : 0 < y := Real.exp_pos _
  have hs : 0 < x+y+1 := by positivity
  unfold bcTwistTraceArgument bcTwistTraceScale
  change (((x+y+1)^2/(x*y)-4)/(2*((x+y+1)^2/(x*y))))*((x+y+1)^2/y)-1 = _
  field_simp [hx.ne',hy.ne',hs.ne']
  ring

/-- Strict positivity of the physical inverse crossing coordinate's
hyperbolic cosine argument throughout the actual angle cell. -/
theorem actual_bc_two_leaf_twist_argument_gt_one (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) :
    1 < bcTwistTraceArgument (bcTwoLeafTracePair (bcAngleLogLambdaRatios p)) := by
  rw [bc_twist_argument_readout]
  have h := actual_bc_two_leaf_log_ratios_branch p hp
  have h' : 0 < 1 + Real.exp (bcAngleLogLambdaRatios p).1 -
      Real.exp (bcAngleLogLambdaRatios p).2 := by linarith
  exact lt_add_of_pos_right _ (div_pos (sq_pos_of_pos h') (by positivity))

/-- The hyperbolic sine in the inverse crossing trace is the same
physical axial trace speed multiplied by the fixed-cuff coefficient. -/
theorem actual_bc_two_leaf_twist_trace_speed_normalization (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) :
    let z := bcTwoLeafTracePair (bcAngleLogLambdaRatios p)
    Real.sinh (Real.arcosh (bcTwistTraceArgument z)) =
      bcTwistTraceScale z.1 * bcTwoLeafAxialTraceSpeed p := by
  intro z
  let u := bcAngleLogLambdaRatios p
  let x := Real.exp u.1
  let y := Real.exp u.2
  let s := x+y+1
  let X := z.1
  let Y := z.2
  let k := bcTwistTraceScale X
  let A := (X-2)/2
  let B := bcTwistTraceArgument z
  let H := Real.sinh (Real.arcosh A)
  let K := Real.sinh (Real.arcosh B)
  let J := LinearMap.det (bcTwoLeafTracePairDerivative u).toLinearMap
  have hx : 0 < x := Real.exp_pos _
  have hy : 0 < y := Real.exp_pos _
  have hs : 0 < s := by unfold s; positivity
  have hX : 4 < X := bc_two_leaf_trace_pair_first_gt_four u
  have hB : 1 < B := actual_bc_two_leaf_twist_argument_gt_one p hp
  have hA : 1 < A := by unfold A; linarith
  have hH : 0 < H := Real.sinh_pos_iff.mpr (Real.arcosh_pos hA)
  have hK : 0 < K := Real.sinh_pos_iff.mpr (Real.arcosh_pos hB)
  have hk : 0 < k := bc_trace_twist_scale_pos X hX
  have hJ : 0 < J := actual_bc_two_leaf_shifted_trace_det_pos p hp
  have hH2 : H^2 = X*(X-4)/4 := by
    unfold H
    rw [Real.sinh_arcosh hA.le,Real.sq_sqrt (by nlinarith only [hA])]
    unfold A
    ring
  have hK2 : K^2 = (k*Y-1)^2-1 := by
    unfold K
    rw [Real.sinh_arcosh hB.le,Real.sq_sqrt (by nlinarith only [hB])]
    rfl
  have hSquare : (J*k)^2 = (2*H*K)^2 := by
    rw [show (2*H*K)^2 = 4*H^2*K^2 by ring,hH2,hK2]
    have hJ₀ : J = X*Y*(1+x-y)/s := bc_two_leaf_trace_pair_derivative_det u
    rw [hJ₀]
    change ((X*Y*(1+x-y)/s)*((X-4)/(2*X)))^2 =
        4*(X*(X-4)/4)*(((X-4)/(2*X)*Y-1)^2 - 1)
    change (((s^2/(x*y))*(s^2/y)*(1+x-y)/s)*((s^2/(x*y)-4)/(2*(s^2/(x*y)))))^2 =
        4*((s^2/(x*y))*(s^2/(x*y)-4)/4)*
          ((((s^2/(x*y)-4)/(2*(s^2/(x*y))))*(s^2/y)-1)^2 - 1)
    field_simp [hx.ne',hy.ne',hs.ne']
    unfold s
    ring
  have hEq : J*k = 2*H*K := by
    have hProd : (J*k-2*H*K)*(J*k+2*H*K) = 0 := by linear_combination hSquare
    have hPos : 0 < J*k+2*H*K := add_pos (mul_pos hJ hk) (mul_pos (mul_pos zero_lt_two hH) hK)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right hPos.ne')
  have hHalve : (bcTwoLeafLengthCrossingTrace p).1 / 2 = Real.arcosh A := by
    unfold bcTwoLeafLengthCrossingTrace
    change (2 * Real.arcosh A) / 2 = Real.arcosh A
    ring
  rw [bcTwoLeafAxialTraceSpeed,hHalve]
  change K = k * (J/(2*H))
  rw [←mul_div_assoc]
  apply (eq_div_iff (mul_pos zero_lt_two hH).ne').mpr
  linear_combination -hEq

/-- At fixed cuff trace, the signed inverse trace has the reciprocal
physical twist derivative at the original BC value. -/
theorem actual_bc_two_leaf_twist_inverse_hasDerivAt (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) :
    let z := bcTwoLeafTracePair (bcAngleLogLambdaRatios p)
    HasDerivAt (fun Y => -Real.arcosh (bcTwistTraceScale z.1 * Y - 1))
      (-(bcTwoLeafAxialTraceSpeed p)⁻¹) z.2 := by
  intro z
  let k := bcTwistTraceScale z.1
  let B := bcTwistTraceArgument z
  have hk : 0 < k := bc_trace_twist_scale_pos _ (bc_two_leaf_trace_pair_first_gt_four _)
  have hB : 1 < B := actual_bc_two_leaf_twist_argument_gt_one p hp
  have h := (Real.hasDerivAt_arcosh (mem_Ioi.mpr hB)).comp z.2
    (((hasDerivAt_id z.2).const_mul k).sub_const 1)
  have hS := actual_bc_two_leaf_twist_trace_speed_normalization p hp
  change Real.sinh (Real.arcosh B) = k * bcTwoLeafAxialTraceSpeed p at hS
  have he : (Real.sqrt (B^2-1))⁻¹ * k = (bcTwoLeafAxialTraceSpeed p)⁻¹ := by
    rw [← Real.sinh_arcosh hB.le,hS,mul_inv_rev,inv_mul_cancel_right₀ hk.ne']
  rw [← he]
  change HasDerivAt (-(fun Y : ℝ => Real.arcosh (k * Y - 1))) _ _
  simpa only [id_eq,Function.comp_def,mul_one] using h.neg

end WP.V5.Brownian.BC.FiniteForestGeometry
