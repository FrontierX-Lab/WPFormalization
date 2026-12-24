import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNTwistStripAlgebra
import Papers.WP.Proof.Geometry.DiscreteDiagonalStabilizer
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The elementary cut translation acts on the genuine cusp rows
by the same diagonal motion as the original FN twist. -/

noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_inv diagonal_val)

namespace WP.V5.Brownian.BC

private theorem actual_origin_twisted_row_components (A : SL(2, ℝ)) (t : ℝ) :
    (A*(diagonal t)⁻¹) 1 0 = A 1 0 * Real.exp (-t/2) ∧
      (A*(diagonal t)⁻¹) 1 1 = A 1 1 * Real.exp (t/2) := by
  have he : -t/2 = -(t/2) := by ring
  constructor <;>
    simp [diagonal_inv,diagonal_val,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
      Fin.sum_univ_two,he,Real.exp_neg]

/-- A true axial period multiplies the finite endpoint coordinate by
the exponential of the same geometric length, and changes both row
log-scales by the same half-length. -/
theorem actual_origin_twist_period_cusp_row (A : SL(2, ℝ)) (L : ℝ) (hA : A 1 0 ≠ 0) :
    let N := A * (diagonal L)⁻¹
    (-(N 1 1 / N 1 0) = Real.exp L * (-(A 1 1 / A 1 0))) ∧
      Real.log (|N 1 0|) = Real.log (|A 1 0|) - L / 2 := by
  intro N
  have hE := actual_origin_twisted_row_components A L
  have hExp : Real.exp (L/2) / Real.exp (-L/2) = Real.exp L := by
    rw [←Real.exp_sub]
    congr 1
    ring
  constructor
  · change -((A*(diagonal L)⁻¹) 1 1 / (A*(diagonal L)⁻¹) 1 0) = _
    rw [hE.1,hE.2,mul_div_mul_comm,hExp]
    ring
  · change Real.log |(A*(diagonal L)⁻¹) 1 0| = _
    rw [hE.1,abs_mul,abs_of_pos (Real.exp_pos _),
      Real.log_mul (abs_ne_zero.mpr hA) (Real.exp_ne_zero _),Real.log_exp]
    ring

/-- The exact derivative for the physical original lambda of a crossing
edge when the first cusp row is moved by the actual signed twist. -/
theorem actual_origin_twist_crossing_lambda_hasDerivAt
    (A B : SL(2, ℝ)) (x y : ℝ) (hx : x < 0) (hy : 0 < y)
    (hA₀ : A 1 0 ≠ 0) (hB₀ : B 1 0 ≠ 0)
    (hA : A 1 1 = -x * A 1 0) (hB : B 1 1 = -y * B 1 0) :
    HasDerivAt (fun t => Real.log (actualOriginPhysicalLambda (A*(diagonal t)⁻¹) B))
      (actualOriginCrossingTwistRate x y) 0 := by
  let f (t : ℝ) := x*Real.exp (t/2)-y*Real.exp (-t/2)
  have hLambda (t : ℝ) :
      actualOriginPhysicalLambda (A*(diagonal t)⁻¹) B = |A 1 0 * B 1 0| * |f t| := by
    unfold actualOriginPhysicalLambda
    rw [(actual_origin_twisted_row_components A t).1,(actual_origin_twisted_row_components A t).2,
      hA,hB,show A 1 0*Real.exp (-t/2)*(-y*B 1 0) -
        (-x*A 1 0)*Real.exp (t/2)*B 1 0 = (A 1 0*B 1 0)*f t by dsimp only [f]; ring,abs_mul]
  have hF (t : ℝ) : f t ≠ 0 := by
    exact (sub_neg.mpr ((mul_neg_of_neg_of_pos hx (Real.exp_pos _)).trans
      (mul_pos hy (Real.exp_pos _)))).ne
  have hEq : (fun t => Real.log (actualOriginPhysicalLambda (A*(diagonal t)⁻¹) B)) =
      fun t => Real.log |A 1 0*B 1 0| + Real.log (f t) := by
    funext t
    rw [hLambda,Real.log_mul (abs_ne_zero.mpr (mul_ne_zero hA₀ hB₀))
      (abs_ne_zero.mpr (hF t)),Real.log_abs (f t)]
  rw [hEq]
  have hT : HasDerivAt (fun t : ℝ => t/2) (1/2) 0 :=
    (hasDerivAt_id (0 : ℝ)).div_const _
  have hT' : HasDerivAt (fun t : ℝ => -t/2) (-1/2) 0 :=
    ((hasDerivAt_id (0 : ℝ)).neg).div_const _
  have hFd : HasDerivAt f ((x+y)/2) 0 := by
    convert (hT.exp.const_mul x).sub (hT'.exp.const_mul y) using 1
    norm_num
    ring
  have hD := ((Real.hasDerivAt_log (hF 0)).comp 0 hFd).const_add (Real.log |A 1 0*B 1 0|)
  have hRate : (f 0)⁻¹ * ((x+y)/2) = actualOriginCrossingTwistRate x y := by
    simp only [actualOriginCrossingTwistRate,f,neg_zero,zero_div,Real.exp_zero,mul_one]
    field_simp [sub_ne_zero.mpr (hx.trans hy).ne]
  simpa only [Function.comp_def,hRate] using hD

end WP.V5.Brownian.BC
