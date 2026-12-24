import Papers.WP.Proof.Analysis.KernelPositivity

/-! Reality of the Taylor coefficients in the coefficient positivity lemma. -/
noncomputable section

namespace WP.Analysis

open Filter
open scoped Topology

private lemma real_taylor_from_real_germ (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (hr : ∀ᶠ x : ℝ in 𝓝 0, (f x).im = 0) : RealCoefficients f := by
  have h : ∀ m : ℕ, ∀ᶠ x : ℝ in 𝓝 0, (iteratedDeriv m f x).im = 0 := by
    intro m
    induction m with
    | zero => simpa only [iteratedDeriv_zero] using hr
    | succ m ih =>
      have ha : AnalyticAt ℂ (iteratedDeriv m f) 0 := by
        simpa only [iteratedDeriv_eq_iterate] using hf.iterated_deriv m
      have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
        simpa using Complex.continuous_ofReal.tendsto (0 : ℝ)
      filter_upwards [ht.eventually ha.eventually_analyticAt,
        eventually_eventually_nhds.mpr ih] with x hx he
      have hd : HasDerivAt (fun y : ℝ => (iteratedDeriv m f y).im)
          (deriv (iteratedDeriv m f) x).im x :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hx.differentiableAt.hasDerivAt.comp_ofReal
      rw [iteratedDeriv_succ]
      exact hd.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he)
  intro m
  have hz : (iteratedDeriv m f 0).im = 0 := by simpa using (h m).self_of_nhds
  simp [WP.coeff, Complex.div_im, hz]

private lemma H_im_of_real (Y x : ℝ) : (H Y x).im = 0 := by
  have h : HasSum (fun n => WP.coeff (H Y) n * (x : ℂ) ^ n) (H Y x) := by
    convert Complex.hasSum_taylorSeries_of_entire (H_differentiable Y) 0 (x : ℂ) using 1
    ext n
    simp only [WP.coeff, sub_zero, smul_eq_mul]
    ring
  have e : (fun n => (WP.coeff (H Y) n * (x : ℂ) ^ n).im) = fun _ => 0 := by
    funext n
    rw [coeff_H_formula, ← Complex.ofReal_pow]
    simp [Complex.div_im, Complex.mul_im, iteratedDeriv_X_im_ofReal, -Complex.ofReal_pow]
  have h' := h.mapL Complex.imCLM
  simp only [Complex.imCLM_apply, e] at h'
  exact h'.unique hasSum_zero

theorem H_negative_power_real (Y : ℝ) (hY : Y ∈ Set.Ico 0 y₀) (h : ℝ) :
    RealCoefficients (fun z => Complex.exp (-(h : ℂ) * Complex.log (H Y z))) := by
  have hp : 0 < (H Y 0).re := by
    rw [H_zero, derivX_ofReal]
    exact a_pos Y hY
  have ha := (H_differentiable Y).analyticAt 0
  have hs : H Y 0 ∈ Complex.slitPlane := Or.inl hp
  apply real_taylor_from_real_germ _ (analyticAt_const.mul (ha.clog hs)).cexp
  have hc : Continuous (fun x : ℝ => (H Y x).re) :=
    Complex.continuous_re.comp ((H_differentiable Y).continuous.comp Complex.continuous_ofReal)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (by simpa using hp))] with x hx
  have he : H Y x = ((H Y x).re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact H_im_of_real Y x
  change (Complex.exp (-(h : ℂ) * Complex.log (H Y x))).im = 0
  rw [he, ← Complex.ofReal_log (le_of_lt hx), ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, Complex.ofReal_im]

theorem H_logarithmic_slope_real (Y : ℝ) (hY : Y ∈ Set.Ico 0 y₀) :
    RealCoefficients (fun z => -deriv (H Y) z / H Y z) := by
  intro m
  have ha : H (Y : ℂ) 0 ≠ 0 := by
    rw [H_zero, derivX_ofReal]
    exact_mod_cast a_ne_zero Y hY
  have hp := congrArg (PowerSeries.coeff m)
    (logarithmic_slope_taylor (H Y) ((H_differentiable Y).analyticAt 0) ha)
  simp only [taylor_coeff, PowerSeries.coeff_derivative, H_zero] at hp
  change WP.coeff (fun z => -deriv (H Y) z / H Y z) m =
    logKernelCoeff (m+1) Y * (m+1 : ℂ) at hp
  rw [hp]
  simp [Complex.mul_im, logKernelCoeff_real_value (m+1) Y hY]

theorem a_inverse_parameter_real : RealCoefficients (fun Y => (deriv X Y)⁻¹) := by
  apply realCoefficients_inv (X_differentiable.analyticAt 0).deriv
  · rw [derivX_zero]
    exact one_ne_zero
  · simpa only [iteratedDeriv_one] using realCoefficients_iteratedDeriv_X 1

theorem reciprocal_K_parameter_real (l : ℕ) :
    RealCoefficients (fun Y => WP.coeff (fun z => (K Y z)⁻¹) l) := by
  have ha : deriv X (0 : ℂ) ≠ 0 := by rw [derivX_zero]; exact one_ne_zero
  apply realCoefficients_congr
    (realCoefficients_mul ((X_differentiable.analyticAt 0).deriv.inv ha)
      (kInverseCoeff_analyticAt l 0 ha) a_inverse_parameter_real (kInverseCoeff_parameter_real l))
  filter_upwards [((X_differentiable.analyticAt 0).deriv).continuousAt.eventually_ne ha] with Y hY
  dsimp only [kInverseCoeff, Pi.inv_apply]
  rw [← mul_assoc, inv_mul_cancel₀ hY, one_mul]

theorem logKernelCoeff_derivative_real (m q : ℕ) :
    (iteratedDeriv q (logKernelCoeff m) 0).im = 0 := by
  have he : iteratedDeriv q (logKernelCoeff m) 0 =
      WP.coeff (logKernelCoeff m) q * q.factorial := by
    exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.factorial_ne_zero)).symm
  rw [he]
  simp [Complex.mul_im, logKernelCoeff_parameter_real m q]

end WP.Analysis

namespace WP

open Analysis

/-- The derivatives and coefficients whose real parts occur in `kernel_positivity`
are real. The constant coefficient is included for each reciprocal. -/
theorem kernel_coefficients_real :
    (∀ m q : ℕ, (iteratedDeriv q (logKernelCoeff m) 0).im = 0) ∧
    (∀ Y ∈ Set.Ico 0 y₀, ∀ h : ℝ,
      RealCoefficients (fun z => Complex.exp (-(h : ℂ) * Complex.log (H Y z)))) ∧
    (∀ Y ∈ Set.Ico 0 y₀, RealCoefficients (fun z => -deriv (H Y) z / H Y z)) ∧
    (∀ l : ℕ, RealCoefficients (fun Y => deriv X Y * coeff (fun z => (K Y z)⁻¹) l) ∧
      RealCoefficients (fun Y => coeff (fun z => (K Y z)⁻¹) l)) ∧
    RealCoefficients (fun Y => (deriv X Y)⁻¹) :=
  ⟨logKernelCoeff_derivative_real, H_negative_power_real, H_logarithmic_slope_real,
    fun l => ⟨kInverseCoeff_parameter_real l, reciprocal_K_parameter_real l⟩,
    a_inverse_parameter_real⟩

end WP
