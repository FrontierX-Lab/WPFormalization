import Papers.WP.Proof.Analysis.Painleve.GIKM.BorelNormalizedConnection

/-! Exact arithmetic of the original PI/native coordinate scale. The
connection expressions below are algebraic expressions in the actual Borel
coefficient, not assertions about either ordered lateral jump. -/
noncomputable section
namespace WP.Analysis.PainleveGIKMConnection
open WP.External WP.External.PainleveAnalytic

lemma original_action_pos : 0 < painleveAction := by
  unfold painleveAction
  positivity

lemma original_stokes_amplitude_pos : 0 < stokesAmplitude := by
  unfold stokesAmplitude
  exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))

lemma original_stokes_amplitude_sq : stokesAmplitude ^ 2 = Real.sqrt 3 / (4 * Real.pi) := by
  have hq : (Real.rpow 3 (1 / 4 : ℝ)) ^ 2 = Real.sqrt 3 := by
    calc
      _ = Real.rpow 3 ((1 / 4 : ℝ) * 2) :=
        (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3) _ 2).symm
      _ = Real.sqrt 3 := by norm_num [Real.sqrt_eq_rpow]
  unfold stokesAmplitude
  rw [div_pow, hq, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  norm_num

/-- The factor converting the original native `x^(-1/2)` amplitude to the
original PI `z^(-1/8)` amplitude under `x=A*z^(5/4)`. -/
theorem original_stokes_coordinate_scale :
    Real.sqrt painleveAction * stokesAmplitude = Real.sqrt (6 / (5 * Real.pi)) := by
  have hsq : (Real.sqrt painleveAction * stokesAmplitude) ^ 2 = 6 / (5 * Real.pi) := by
    rw [mul_pow, Real.sq_sqrt original_action_pos.le, original_stokes_amplitude_sq]
    unfold painleveAction
    have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    field_simp
    nlinarith
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 6 / (5 * Real.pi) by positivity)
  have hl : 0 ≤ Real.sqrt painleveAction * stokesAmplitude :=
    mul_nonneg (Real.sqrt_nonneg _) original_stokes_amplitude_pos.le
  have hh := Real.sqrt_nonneg (6 / (5 * Real.pi))
  nlinarith

/-- The original numerical GIKM `-S1`, after the same coordinate scaling. -/
theorem original_stokes_complex_scale :
    (Real.sqrt painleveAction : ℂ) * (-S₁) =
      Complex.I * (Real.sqrt (6 / (5 * Real.pi)) : ℂ) := by
  calc
    _ = Complex.I * ((Real.sqrt painleveAction * stokesAmplitude : ℝ) : ℂ) := by
      unfold S₁
      push_cast
      ring
    _ = _ := by rw [original_stokes_coordinate_scale]

/-- Algebraic expression occurring in the CCH local-singularity convention.
Its identification with any ordered Laplace jump is not asserted here. -/
def nativeConnectionExpression (S : ℂ) : ℂ :=
  -(2 : ℂ) * Complex.I * (Real.sqrt Real.pi : ℂ) * S

/-- The same algebraic expression in the original PI coordinate. -/
def piConnectionExpression (S : ℂ) : ℂ :=
  nativeConnectionExpression S / (Real.sqrt painleveAction : ℂ)

/-- Exactly which numerical Borel coefficient would give the original GIKM
constant under this specified algebraic expression. This equivalence neither
proves that value nor identifies lateral sides. -/
theorem piConnectionExpression_eq_original_iff (S : ℂ) :
    piConnectionExpression S = -S₁ ↔
      S = -((Real.sqrt painleveAction * stokesAmplitude / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) := by
  have ha : (Real.sqrt painleveAction : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr original_action_pos).ne'
  have hp : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  unfold piConnectionExpression nativeConnectionExpression S₁
  push_cast
  constructor
  · intro h
    field_simp [ha, hp] at h ⊢
    linear_combination -h
  · intro h
    rw [h]
    field_simp [ha, hp]

/-- The proved actual local coefficient gives a positive imaginary algebraic
native expression in this convention. This is not a lateral-jump theorem. -/
theorem actual_nativeConnectionExpression_sign :
    (nativeConnectionExpression PainleveCCHActual.actualCCHLocalS).re = 0 ∧
      0 < (nativeConnectionExpression PainleveCCHActual.actualCCHLocalS).im := by
  rcases PainleveCCHActual.actualCCHLocalS_sign with ⟨hi, hr⟩
  constructor
  · simp [nativeConnectionExpression, Complex.mul_re, hi]
  · have hp := Real.sqrt_pos.mpr Real.pi_pos
    have hn : 0 < (-2 * Real.sqrt Real.pi) * PainleveCCHActual.actualCCHLocalS.re :=
      mul_pos_of_neg_of_neg (by nlinarith) hr
    simpa [nativeConnectionExpression, Complex.mul_im, hi] using hn

end WP.Analysis.PainleveGIKMConnection
