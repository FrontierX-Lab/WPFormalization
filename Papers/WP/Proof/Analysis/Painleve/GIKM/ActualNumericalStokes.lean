import Papers.WP.Proof.Analysis.Painleve.GIKM.StokesCoordinateScale
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSymbolicFixedOrder

/-! Exact original numerical Stokes reduction. This file proves an
arithmetic equivalence; it does not prove the numerical value of actual S. -/
noncomputable section
namespace WP.Analysis.PainleveConditionalGIKM
open PainleveCCHActual PainleveGIKMConnection PainleveOrderedJumpActual
open WP.External WP.External.PainleveAnalytic

lemma original_local_stokes_scale :
    Real.sqrt painleveAction * stokesAmplitude / (2 * Real.sqrt Real.pi) =
      Real.sqrt (6 / 5) / (2 * Real.pi) := by
  rw [original_stokes_coordinate_scale]
  have hmul : Real.sqrt (6 / (5 * Real.pi)) * Real.sqrt Real.pi = Real.sqrt (6 / 5) := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 6 / (5 * Real.pi))]
    congr 1
    field_simp
  have hs := Real.sq_sqrt Real.pi_pos.le
  have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) hp)
    (mul_ne_zero (by norm_num) Real.pi_pos.ne')).mpr
  linear_combination 2 * Real.sqrt Real.pi * hmul -
    2 * Real.sqrt (6 / (5 * Real.pi)) * hs

/-- The actual symbolic multiplier is the previously fixed original
connection expression on the very same actual local witness. -/
lemma actual_multiplier_eq_connection :
    piStokesMultiplier = piConnectionExpression actualCCHLocalS := by
  unfold piStokesMultiplier nativeStokesMultiplier piConnectionExpression nativeConnectionExpression
  rfl

/-- Only this one explicit numerical equality remains as a premise below.
No numerical evaluation is claimed by this exact equivalence. -/
theorem actual_numerical_stokes_iff :
    actualCCHLocalS = -((Real.sqrt (6 / 5) / (2 * Real.pi) : ℝ) : ℂ) ↔
      piStokesMultiplier = -S₁ := by
  rw [actual_multiplier_eq_connection, piConnectionExpression_eq_original_iff,
    original_local_stokes_scale]

end WP.Analysis.PainleveConditionalGIKM
