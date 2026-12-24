module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace WP.V5.Task2.CriticalMoving.CauchyJump

/-- The probability density of the Poisson kernel on a horizontal line. -/
def poissonDensity (ε x : ℝ) : ℝ := ε / (Real.pi * (x ^ 2 + ε ^ 2))

theorem poissonDensity_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ poissonDensity ε x := by
  unfold poissonDensity
  positivity

private theorem poissonDensity_rescale {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    poissonDensity ε x = (ε⁻¹ / Real.pi) * (1 + (ε⁻¹ * x) ^ 2)⁻¹ := by
  have hn : x ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hn' : 1 + (ε⁻¹ * x) ^ 2 ≠ 0 := by positivity
  unfold poissonDensity
  field_simp [Real.pi_ne_zero, hε, hn, hn']
  ring

theorem poissonDensity_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable (poissonDensity ε) volume := by
  change Integrable (fun x ↦ poissonDensity ε x) volume
  simp_rw [poissonDensity_rescale hε.ne']
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero hε.ne')).const_mul _

theorem integral_poissonDensity {ε : ℝ} (hε : 0 < ε) :
    (∫ x, poissonDensity ε x) = 1 := by
  simp_rw [poissonDensity_rescale hε.ne']
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq]
  rw [abs_of_pos (inv_pos.mpr hε)]
  field_simp [Real.pi_ne_zero, hε.ne']

theorem poissonDensity_continuous {ε : ℝ} (hε : 0 < ε) : Continuous (poissonDensity ε) := by
  have hsq : Continuous (fun x : ℝ ↦ x ^ 2 + ε ^ 2) :=
    (continuous_id.pow 2).add continuous_const
  exact continuous_const.div (continuous_const.mul hsq) fun x ↦ by positivity

/-- The two actual resolvents differ by the signed normalized real Poisson
kernel, with the factor required by the original distributional target. -/
theorem resolvent_jump_eq_poissonDensity {ε : ℝ} (hε : 0 < ε) (x t : ℝ) :
    (((x : ℂ) + Complex.I * (ε : ℂ) - (t : ℂ))⁻¹ -
      ((x : ℂ) - Complex.I * (ε : ℂ) - (t : ℂ))⁻¹) =
        -2 * (Real.pi : ℂ) * Complex.I * (poissonDensity ε (x - t) : ℂ) := by
  have hp : (x : ℂ) + Complex.I * (ε : ℂ) - (t : ℂ) ≠ 0 := by
    intro he
    have him := congrArg Complex.im he
    simp [Complex.add_im, Complex.sub_im, Complex.mul_im, hε.ne'] at him
  have hm : (x : ℂ) - Complex.I * (ε : ℂ) - (t : ℂ) ≠ 0 := by
    intro he
    have him := congrArg Complex.im he
    simp [Complex.sub_im, Complex.mul_im, hε.ne'] at him
  have hden : (x - t) ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hdenC : ((x : ℂ) - (t : ℂ)) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden
  unfold poissonDensity
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp, hm, hdenC, hpi]
  ring_nf
  simp
  ring

end WP.V5.Task2.CriticalMoving.CauchyJump
