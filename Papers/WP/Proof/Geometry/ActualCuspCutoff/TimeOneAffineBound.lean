import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneMoment
import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneTruncation

/-! Local affine derivative comparison against one fixed integrable radial moment. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Topology ContDiff

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.CutoffSmoothing
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.OriginalWeakForm

open WP.V5.Spectral.PlanarCutoffs.TimeOne.Compact

theorem affine_norm_bound (a b : ℝ) (gx gy : Plane → ℂ) (w : ℍ) (c : ℝ) (hc : 0 ≤ c)
    (hx : |a + b * w.re| ≤ 4 * c * w.im) (hy : |b * w.im| ≤ 4 * c * w.im) :
    ‖fieldDerivative a b gx gy w‖ ≤ 8 * c * ‖normalizedWeakGradient gx gy w‖ := by
  let X := ‖gx (planeCoordinates w)‖
  let Y := ‖gy (planeCoordinates w)‖
  have hi : ‖fieldDerivative a b gx gy w‖ ≤ X * (4 * c * w.im) + Y * (4 * c * w.im) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  apply hi.trans
  rw [show X * (4 * c * w.im) + Y * (4 * c * w.im) =
      8 * c * ((X + Y) * w.im / 2) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [norm_normalizedWeakGradient_sq]
  change _ ≤ w.im ^ 2 * (X ^ 2 + Y ^ 2)
  nlinarith only [sq_nonneg ((X - Y) * w.im), sq_nonneg (X * w.im), sq_nonneg (Y * w.im)]

theorem local_cosh_bound (p z q : ℍ) (hz : dist p z ≤ 1) :
    Real.cosh (dist q p) ≤ Real.cosh (dist z q) * Real.exp 1 := by
  have h : dist q p ≤ dist z q + 1 := by
    rw [dist_comm q p]
    exact (dist_triangle p z q).trans (by linarith)
  apply le_trans (b := Real.cosh (dist z q + 1))
  · rw [Real.cosh_le_cosh,abs_of_nonneg dist_nonneg,abs_of_nonneg (by positivity)]
    exact h
  have hs : Real.sinh (dist z q) ≤ Real.cosh (dist z q) := by
    have hh := Real.cosh_sub_sinh (dist z q)
    linarith only [hh,Real.exp_pos (-(dist z q))]
  rw [Real.cosh_add, ← Real.cosh_add_sinh, mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (Real.sinh_nonneg_iff.mpr zero_le_one))

def comparison : ℝ := Real.exp 81 * 8 * Real.exp 1 ^ 7 * totalWeight

theorem comparison_pos : 0 < comparison := by
  have := totalWeight_pos
  unfold comparison
  positivity

theorem weighted_truncation (n : ℕ) {w : ℝ} (hw : 0 < w) (p z q : ℍ)
    (hz : dist p z ≤ 1) :
    ‖pointKernel (truncation n hw) z q‖ * (8 * Real.cosh (dist z q)) ≤
      tailWeight p q * (comparison * (1 + w ^ 2)⁻¹) := by
  have hm := totalWeight_pos
  have hq := Real.cosh_pos (dist z q)
  have hc := Real.cosh_pos (dist q p)
  apply (mul_le_mul_of_nonneg_right (truncation_bound n hw z q) (by positivity :
    0 ≤ 8 * Real.cosh (dist z q))).trans
  unfold tailWeight envelope comparison
  field_simp
  have H := pow_le_pow_left₀ hc.le (local_cosh_bound p z q hz) 7
  rw [mul_pow] at H
  exact H

end WP.V5.Spectral.PlanarCutoffs.TimeOne
