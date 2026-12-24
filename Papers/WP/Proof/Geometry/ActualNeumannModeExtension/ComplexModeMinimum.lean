import Papers.WP.Proof.Geometry.ActualNeumannModeExtension.ModeMinimum

/-! Full complex amplitudes in the actual period-one Fourier mode energy.
Real and imaginary parts add with coefficient one, and the exact cosh profile
has the paper's free waist and prescribed full outer value. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

def complexModeEnergy (a T : ℝ) (u : ℝ → ℂ) : ℝ :=
  ∫ x in 0..T, ‖deriv u x‖ ^ 2 + a ^ 2 * ‖u x‖ ^ 2

theorem complexModeEnergy_eq_parts (a T : ℝ) (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) :
    complexModeEnergy a T u = realModeEnergy a T (fun x => (u x).re) +
      realModeEnergy a T (fun x => (u x).im) := by
  have hre : ContDiff ℝ 1 (fun x => (u x).re) := Complex.reCLM.contDiff.comp hu
  have him : ContDiff ℝ 1 (fun x => (u x).im) := Complex.imCLM.contDiff.comp hu
  have hiRe : IntervalIntegrable
      (fun x => deriv (fun y => (u y).re) x ^ 2 + a ^ 2 * (u x).re ^ 2) volume 0 T :=
    (((hre.continuous_deriv le_rfl).pow 2).add
      ((hre.continuous.pow 2).const_mul (a ^ 2))).intervalIntegrable 0 T
  have hiIm : IntervalIntegrable
      (fun x => deriv (fun y => (u y).im) x ^ 2 + a ^ 2 * (u x).im ^ 2) volume 0 T :=
    (((him.continuous_deriv le_rfl).pow 2).add
      ((him.continuous.pow 2).const_mul (a ^ 2))).intervalIntegrable 0 T
  have hdRe (x : ℝ) : deriv (fun y => (u y).re) x = (deriv u x).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (((hu.differentiable (by norm_num)) x).hasDerivAt)).deriv
  have hdIm (x : ℝ) : deriv (fun y => (u y).im) x = (deriv u x).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
      (((hu.differentiable (by norm_num)) x).hasDerivAt)).deriv
  rw [realModeEnergy, realModeEnergy, ← intervalIntegral.integral_add hiRe hiIm]
  apply intervalIntegral.integral_congr
  intro x _
  change ‖deriv u x‖ ^ 2 + a ^ 2 * ‖u x‖ ^ 2 =
    (deriv (fun y => (u y).re) x ^ 2 + a ^ 2 * (u x).re ^ 2) +
      (deriv (fun y => (u y).im) x ^ 2 + a ^ 2 * (u x).im ^ 2)
  rw [hdRe, hdIm]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem complexModeEnergy_lower_bound (a T : ℝ) (hT : 0 ≤ T)
    (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) :
    a * Real.tanh (a * T) * ‖u T‖ ^ 2 ≤ complexModeEnergy a T u := by
  have hr := realModeEnergy_lower_bound a T hT (fun x => (u x).re)
    (Complex.reCLM.contDiff.comp hu)
  have hi := realModeEnergy_lower_bound a T hT (fun x => (u x).im)
    (Complex.imCLM.contDiff.comp hu)
  rw [complexModeEnergy_eq_parts a T u hu]
  have heq : a * Real.tanh (a * T) = modeLogDerivative a T := by
    rw [Real.tanh_eq_sinh_div_cosh, modeLogDerivative]
    ring
  rw [heq, Complex.sq_norm, Complex.normSq_apply]
  nlinarith

def complexFreeMode (a T : ℝ) (c : ℂ) (x : ℝ) : ℂ := (freeModeProfile a T x : ℂ) * c

theorem contDiff_complexFreeMode (a T : ℝ) (c : ℂ) :
    ContDiff ℝ 1 (complexFreeMode a T c) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_freeModeProfile a T)).mul contDiff_const

theorem hasDerivAt_complexFreeMode (a T : ℝ) (c : ℂ) (x : ℝ) :
    HasDerivAt (complexFreeMode a T c) (((deriv (freeModeProfile a T) x : ℝ) : ℂ) * c) x := by
  have h := (hasDerivAt_freeModeProfile a T x).ofReal_comp.mul_const c
  rwa [← (hasDerivAt_freeModeProfile a T x).deriv] at h

theorem complexFreeMode_outer_value (a T : ℝ) (c : ℂ) : complexFreeMode a T c T = c := by
  simp only [complexFreeMode, freeModeProfile_outer_value, Complex.ofReal_one, one_mul]

theorem complexFreeMode_free_waist (a T : ℝ) (c : ℂ) : deriv (complexFreeMode a T c) 0 = 0 := by
  rw [(hasDerivAt_complexFreeMode a T c 0).deriv, freeModeProfile_free_waist]
  simp

/-- Exact full complex mode coefficient, including all angular mass one. -/
theorem complexFreeMode_energy (a T : ℝ) (c : ℂ) :
    complexModeEnergy a T (complexFreeMode a T c) =
      a * Real.tanh (a * T) * ‖c‖ ^ 2 := by
  have heq : (fun x => ‖deriv (complexFreeMode a T c) x‖ ^ 2 +
      a ^ 2 * ‖complexFreeMode a T c x‖ ^ 2) =
      fun x => ‖c‖ ^ 2 * (deriv (freeModeProfile a T) x ^ 2 +
        a ^ 2 * freeModeProfile a T x ^ 2) := by
    funext x
    rw [(hasDerivAt_complexFreeMode a T c x).deriv]
    simp only [complexFreeMode, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [complexModeEnergy, heq, intervalIntegral.integral_const_mul]
  change ‖c‖ ^ 2 * realModeEnergy a T (freeModeProfile a T) = _
  rw [freeModeProfile_energy]
  ring

end WP.V5.Stage1.FermiCollar
