import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyRows

/-! The reflected Cartan frame reads the actual upper half-plane branch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.ScreenedFiniteCap WPSource

namespace Physical.Holonomy.Goldman.Periods.Reflection

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open scoped UpperHalfPlane
local notation "SL₂" => SL(2, ℝ)

def orientedFrame (z : ℂ) (t : ℝ) := mirrorSL (halfFrame z t)

theorem oriented_row {z : ℂ} (hy : 0 < z.im) (t : ℝ) :
    complexRow (orientedFrame z t) 1 =
      (Real.cos t - Complex.I * Real.sin t) / (Real.sqrt z.im : ℂ) := by
  have h : (orientedFrame z t).val = mirror (model z.re (Real.sqrt z.im) t) := by
    rw [← halfFrame_matrix _ hy]
    rfl
  rw [complexRow, h, mirror_entries]
  have hs := (Real.sqrt_pos.mpr hy).ne'
  apply Complex.ext <;>
    simp [model, triangular, turn, Matrix.mul_apply, Fin.sum_univ_two,
      -Complex.ofReal_sin, -Complex.ofReal_cos] <;> field_simp

theorem oriented_position {z : ℂ} (hy : 0 < z.im) (t : ℝ) :
    complexRow (orientedFrame z t) 0 = z * complexRow (orientedFrame z t) 1 := by
  have h : (orientedFrame z t).val = mirror (model z.re (Real.sqrt z.im) t) := by
    rw [← halfFrame_matrix _ hy]
    rfl
  rw [complexRow, complexRow, h, mirror_entries]
  have hs := (Real.sqrt_pos.mpr hy).ne'
  have h₂ := Real.sq_sqrt hy.le
  apply Complex.ext <;> simp [model, triangular, turn, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> rw [h₂] <;> ring

theorem oriented_scale {z c : ℂ} (hy : 0 < z.im) (hc : c ≠ 0) (t : ℝ) :
    complexRow (orientedFrame z (branchAngle (Complex.log c) t)) 1 ^ 2 * (-Complex.I * c) =
      (↑(‖c‖ / z.im) : ℂ) * Complex.exp (-Complex.I * t) := by
  have hh := phase_scale (Complex.log c) t
  rw [← Complex.norm_exp, Complex.exp_log hc] at hh
  rw [oriented_row hy, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt hy.le, Complex.ofReal_div]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact congrArg (· / (z.im : ℂ)) hh


end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
