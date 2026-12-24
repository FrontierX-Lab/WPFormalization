import Mathlib

/-! The free-waist Fourier-mode Dirichlet minimum used in the paper's actual
collar extension argument. The tanh coefficient is derived by a completed
square and FTC; no wanted mode-energy estimate is an input. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

def modeLogDerivative (a x : ℝ) : ℝ :=
  a * Real.sinh (a * x) / Real.cosh (a * x)

theorem hasDerivAt_modeLogDerivative (a x : ℝ) :
    HasDerivAt (modeLogDerivative a) (a ^ 2 - modeLogDerivative a x ^ 2) x := by
  have hax : HasDerivAt (fun y : ℝ => a * y) a x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul a
  have hs := hax.sinh
  have hc := hax.cosh
  have h := (hs.const_mul a).div hc (ne_of_gt (Real.cosh_pos (a * x)))
  change HasDerivAt (modeLogDerivative a) _ x at h
  convert h using 1
  unfold modeLogDerivative
  field_simp

theorem continuous_modeLogDerivative (a : ℝ) : Continuous (modeLogDerivative a) := by
  unfold modeLogDerivative
  exact ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).const_mul a).div
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
      (fun x => ne_of_gt (Real.cosh_pos (a * x)))

def realModeEnergy (a T : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ x in 0..T, deriv u x ^ 2 + a ^ 2 * u x ^ 2

/-- Exact completed-square identity; no condition is imposed at the waist 0. -/
theorem realModeEnergy_groundstate (a T : ℝ) (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) :
    realModeEnergy a T u = modeLogDerivative a T * u T ^ 2 +
      ∫ x in 0..T, (deriv u x - modeLogDerivative a x * u x) ^ 2 := by
  have hc : Continuous u := hu.continuous
  have hd : Continuous (deriv u) := hu.continuous_deriv le_rfl
  let d : ℝ → ℝ := fun x =>
    (a ^ 2 - modeLogDerivative a x ^ 2) * u x ^ 2 +
      modeLogDerivative a x * (2 * u x * deriv u x)
  have hdc : Continuous d := by
    dsimp [d]
    exact ((continuous_const.sub ((continuous_modeLogDerivative a).pow 2)).mul (hc.pow 2)).add
      ((continuous_modeLogDerivative a).mul ((hc.const_mul 2).mul hd))
  have hD (x : ℝ) : HasDerivAt (fun y => modeLogDerivative a y * u y ^ 2) (d x) x := by
    convert (hasDerivAt_modeLogDerivative a x).mul
      (((hu.differentiable (by norm_num)) x).hasDerivAt.pow 2) using 1
    dsimp [d]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc (0 : ℝ) T) => hD x) (hdc.intervalIntegrable 0 T)
  have hzero : modeLogDerivative a 0 = 0 := by simp [modeLogDerivative]
  rw [hzero, zero_mul, sub_zero] at hFTC
  have heq : d = fun x => (deriv u x ^ 2 + a ^ 2 * u x ^ 2) -
      (deriv u x - modeLogDerivative a x * u x) ^ 2 := by
    funext x
    dsimp [d]
    ring
  have hiE : IntervalIntegrable (fun x => deriv u x ^ 2 + a ^ 2 * u x ^ 2)
      volume 0 T :=
    ((hd.pow 2).add ((hc.pow 2).const_mul (a ^ 2))).intervalIntegrable 0 T
  have hiS : IntervalIntegrable (fun x => (deriv u x - modeLogDerivative a x * u x) ^ 2)
      volume 0 T :=
    ((hd.sub ((continuous_modeLogDerivative a).mul hc)).pow 2).intervalIntegrable 0 T
  rw [heq] at hFTC
  dsimp only at hFTC
  rw [intervalIntegral.integral_sub hiE hiS] at hFTC
  unfold realModeEnergy
  linarith

/-- The exact natural free-endpoint minimum, with the FULL far-end value. -/
theorem realModeEnergy_lower_bound (a T : ℝ) (hT : 0 ≤ T)
    (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) :
    modeLogDerivative a T * u T ^ 2 ≤ realModeEnergy a T u := by
  rw [realModeEnergy_groundstate a T u hu]
  apply le_add_of_nonneg_right
  exact intervalIntegral.integral_nonneg hT (fun _ _ => sq_nonneg _)

def freeModeProfile (a T x : ℝ) : ℝ := Real.cosh (a * x) / Real.cosh (a * T)

theorem contDiff_freeModeProfile (a T : ℝ) : ContDiff ℝ 1 (freeModeProfile a T) :=
  (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).div_const _

theorem hasDerivAt_freeModeProfile (a T x : ℝ) :
    HasDerivAt (freeModeProfile a T) (a * Real.sinh (a * x) / Real.cosh (a * T)) x := by
  have hax : HasDerivAt (fun y : ℝ => a * y) a x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul a
  have h := hax.cosh.div_const (Real.cosh (a * T))
  change HasDerivAt (freeModeProfile a T) _ x at h
  convert h using 1
  ring

theorem freeModeProfile_free_waist (a T : ℝ) : deriv (freeModeProfile a T) 0 = 0 := by
  rw [(hasDerivAt_freeModeProfile a T 0).deriv]
  simp

theorem freeModeProfile_outer_value (a T : ℝ) : freeModeProfile a T T = 1 :=
  div_self (ne_of_gt (Real.cosh_pos (a * T)))

theorem freeModeProfile_log_derivative (a T x : ℝ) :
    deriv (freeModeProfile a T) x = modeLogDerivative a x * freeModeProfile a T x := by
  rw [(hasDerivAt_freeModeProfile a T x).deriv]
  unfold modeLogDerivative freeModeProfile
  field_simp

/-- The actual explicit harmonic profile attains the derived minimum. -/
theorem freeModeProfile_energy (a T : ℝ) :
    realModeEnergy a T (freeModeProfile a T) = a * Real.tanh (a * T) := by
  rw [realModeEnergy_groundstate a T _ (contDiff_freeModeProfile a T),
    freeModeProfile_outer_value]
  simp only [freeModeProfile_log_derivative, sub_self, one_pow, mul_one]
  rw [zero_pow (by decide : 2 ≠ 0), intervalIntegral.integral_zero, add_zero]
  unfold modeLogDerivative
  rw [Real.tanh_eq_sinh_div_cosh]
  ring

end WP.V5.Stage1.FermiCollar
