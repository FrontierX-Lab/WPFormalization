import Papers.WP.Proof.External.PainleveDefinitions

/-! Elementary normalization identities for the fixed Painlevé action and
Stokes amplitude, independent of intersection and asymptotic inputs. -/
noncomputable section
namespace WP.Analysis

theorem painleveAction_positive : 0 < External.painleveAction := by
  unfold External.painleveAction
  positivity

theorem painleveStokes_positive : 0 < External.stokesAmplitude := by
  unfold External.stokesAmplitude
  exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))

theorem painleveAction_squared : External.painleveAction^2 = (192/25 : ℝ) := by
  unfold External.painleveAction
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem painleveAction_gamma_power (g : ℕ) :
    Real.rpow External.painleveAction (2 * (g : ℝ) - 1 / 2) =
      (192 / 25 : ℝ)^g / Real.sqrt External.painleveAction := by
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_sub painleveAction_positive,
    show 2 * (g : ℝ) = ((2 * g : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, pow_mul, painleveAction_squared]
  congr 1
  norm_num [Real.sqrt_eq_rpow]

end WP.Analysis


namespace WP.HigherOrder

lemma painleveAction_pos : 0 < External.painleveAction :=
  WP.Analysis.painleveAction_positive

lemma painleveAction_sq : External.painleveAction ^ 2 = (192 / 25 : ℝ) :=
  WP.Analysis.painleveAction_squared

end WP.HigherOrder
