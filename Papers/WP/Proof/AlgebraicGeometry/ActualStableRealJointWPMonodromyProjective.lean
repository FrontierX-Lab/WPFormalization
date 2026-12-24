import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyMobius

/-! Exact projective transport of the developing frame by a word. -/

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

theorem oriented_row_mul (A : SL₂) {z : ℂ} (hy : 0 < z.im) (t : ℝ) :
    complexRow (A * orientedFrame z t) 1 = rowFactor A z * complexRow (orientedFrame z t) 1 := by
  rw [complexRow_mul, oriented_position hy, rowFactor]
  ring

theorem oriented_point_mul (A : SL₂) {z : ℂ} (hy : 0 < z.im) (t : ℝ) :
    complexRow (A * orientedFrame z t) 0 =
      mobiusComplex A z * complexRow (A * orientedFrame z t) 1 := by
  rw [oriented_row_mul A hy, ← mul_assoc, rowFactor_apply A hy, complexRow_mul,
    oriented_position hy]
  ring

theorem oriented_projective (A : SL₂) {z c : ℂ} (hy : 0 < z.im) (hc : c ≠ 0) (t : ℝ) :
    proj (orientedFrame (mobiusComplex A z)
      (branchAngle (Complex.log (deriv (mobiusComplex A) z * c)) t)) =
    proj A * proj (orientedFrame z (branchAngle (Complex.log c) t)) := by
  have ht : 0 < (mobiusComplex A z).im :=
    (A • UpperHalfPlane.ofComplex z : ℍ).im_pos
  have hd : deriv (mobiusComplex A) z * c ≠ 0 := by
    rw [rowFactor_deriv A hy]
    exact mul_ne_zero (one_div_ne_zero (pow_ne_zero 2 (rowFactor_ne A hy))) hc
  rw [← map_mul]
  apply complexRow_sign (oriented_position ht _) (oriented_point_mul A hy _)
  apply mul_right_cancel₀ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hd)
  rw [oriented_scale ht hd, rowFactor_ratio A hy, ← oriented_scale hy hc,
    oriented_row_mul A hy, rowFactor_deriv A hy]
  field_simp [rowFactor_ne A hy]


end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
