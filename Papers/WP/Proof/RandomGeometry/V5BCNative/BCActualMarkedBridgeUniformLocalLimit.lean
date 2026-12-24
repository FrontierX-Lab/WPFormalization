import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCIntegerPairBridgeFourierScaling

/-! Uniform local Fourier limit for both original marked lattice coordinates. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- Probability of either endpoint in the product of the original
marked offspring distributions. -/
def actualMarkedBridgePointMass (n : ℕ) (z : ℤ × ℤ) : ℝ :=
  (Measure.pi fun _ : Fin n => actualBCMarkedOffspring).real
    {x | ∑ i, actualBCMarkedOffspringStep (x i) = z}

/-- Center and scale an actual lattice endpoint by the original mean
increment and the square root of the word length. -/
def actualMarkedBridgeScaledEndpoint (n : ℕ) (z : ℤ × ℤ) : ℝ × ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ • ((z.1 : ℝ), (z.2 : ℝ) - (n : ℝ) * actualBCMarkedRedMean)

/-- The real two-coordinate Fourier phase at a centered endpoint. -/
def actualMarkedBridgeEndpointPhase (d u : ℝ × ℝ) : ℂ :=
  Complex.exp ((-(d.1 * u.1 + d.2 * u.2 : ℝ) : ℂ) * Complex.I)

private theorem norm_actualMarkedBridgeEndpointPhase (d u : ℝ × ℝ) :
    ‖actualMarkedBridgeEndpointPhase d u‖ = 1 := by
  simp [actualMarkedBridgeEndpointPhase, Complex.norm_exp, Complex.mul_re]

private theorem measurable_actualMarkedBridgeEndpointPhase (d : ℝ × ℝ) :
    Measurable (actualMarkedBridgeEndpointPhase d) := by
  unfold actualMarkedBridgeEndpointPhase
  fun_prop

private theorem markedBridgeFourier_centered (n : ℕ) (z : ℤ × ℤ) (θ : ℝ × ℝ) :
    (actualBCMarkedOffspringCharacteristic θ)^n * integerPairBridgePhase (-z) θ =
      (actualBCMarkedCenteredCharacteristic θ)^n *
        actualMarkedBridgeEndpointPhase
          ((z.1 : ℝ), (z.2 : ℝ) - (n : ℝ) * actualBCMarkedRedMean) θ := by
  rcases z with ⟨x, y⟩
  simp only [actualBCMarkedCenteredCharacteristic, integerPairBridgePhase, integerBridgePhase,
    actualMarkedBridgeEndpointPhase, Prod.neg_mk]
  rw [mul_pow, ← Complex.exp_nat_mul, mul_assoc (actualBCMarkedOffspringCharacteristic θ ^ n),
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem actualMarkedBridge_scaledFourier_exact {n : ℕ} (hn : 0 < n) (z : ℤ × ℤ) :
    (∫ u, actualMarkedBridgeCenteredKernel n u *
        actualMarkedBridgeEndpointPhase (actualMarkedBridgeScaledEndpoint n z) u
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
      ((n : ℝ) * actualMarkedBridgePointMass n z) • ((2 * Real.pi : ℂ)^2) := by
  let a := Real.sqrt (n : ℝ)
  let F (θ : ℝ × ℝ) :=
    (actualBCMarkedOffspringCharacteristic θ)^n * integerPairBridgePhase (-z) θ
  have hPhase : Measurable (integerPairBridgePhase (-z)) := by
    unfold integerPairBridgePhase integerBridgePhase
    fun_prop
  have hF : Measurable F :=
    (actualBCMarkedOffspring_characteristic_continuous.measurable.pow_const n).mul hPhase
  have ha : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hIntegrand (u : ℝ × ℝ) :
      actualMarkedBridgeCenteredKernel n u *
          actualMarkedBridgeEndpointPhase (actualMarkedBridgeScaledEndpoint n z) u =
        (actualMarkedScaledFourierSquare a).indicator
          (fun v => F (v.1 * a⁻¹, v.2 * a⁻¹)) u := by
    unfold actualMarkedBridgeCenteredKernel
    change (actualMarkedScaledFourierSquare a).indicator
      (fun t => (actualBCMarkedCenteredCharacteristic (a⁻¹ • t)) ^ n) u * _ = _
    by_cases hu : u ∈ actualMarkedScaledFourierSquare a
    · rw [indicator_of_mem hu, indicator_of_mem hu]
      unfold F
      rw [markedBridgeFourier_centered, mul_comm u.1, mul_comm u.2]
      congr 1
      unfold actualMarkedBridgeScaledEndpoint actualMarkedBridgeEndpointPhase
      change Complex.exp ((-(a⁻¹ * (z.1 : ℝ) * u.1 +
        a⁻¹ * ((z.2 : ℝ) - (n : ℝ) * actualBCMarkedRedMean) * u.2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((-((z.1 : ℝ) * (a⁻¹ * u.1) +
          ((z.2 : ℝ) - (n : ℝ) * actualBCMarkedRedMean) * (a⁻¹ * u.2) : ℝ) : ℂ) * Complex.I)
      congr 1
      push_cast
      ring
    · rw [indicator_of_notMem hu, indicator_of_notMem hu, zero_mul]
  simp_rw [hIntegrand]
  change (∫ u, ((Ioc (-Real.pi * a) (Real.pi * a)) ×ˢ
      Ioc (-Real.pi * a) (Real.pi * a)).indicator
        (fun v => F (v.1 * a⁻¹, v.2 * a⁻¹)) u
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) = _
  rw [integerPairBridgeFourier_scale ha F hF, show a^2 = (n : ℝ) from Real.sq_sqrt (by positivity)]
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  have hExact : (∫ θ, F θ ∂(integerBridgeFourierWindow.prod integerBridgeFourierWindow)) =
      actualMarkedBridgePointMass n z • ((2 * Real.pi : ℂ)^2) :=
    integerPairBridge_probability_fourier (n := n) actualBCMarkedOffspring
      actualBCMarkedOffspringStep z
  rw [hExact, smul_smul]

/-- A single error tending to zero bounds every lattice endpoint of the
original marked bridge after Fourier normalization. -/
theorem actualMarkedBridge_uniform_gaussian_fourier (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℤ × ℤ,
      ‖((n : ℝ) * actualMarkedBridgePointMass n z) • ((2 * Real.pi : ℂ)^2) -
        (∫ u, actualMarkedBridgeGaussianKernel u *
            actualMarkedBridgeEndpointPhase (actualMarkedBridgeScaledEndpoint n z) u
          ∂((volume : Measure ℝ).prod (volume : Measure ℝ)))‖ < ε := by
  let ρ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  obtain ⟨g, hg, hgn, hgLimit⟩ := actualMarkedBridge_kernels_domination
  have hErr := actualMarkedBridge_centeredKernel_L1.eventually (gt_mem_nhds hε)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hErr] with n hn hErr
  intro z
  let f := actualMarkedBridgeEndpointPhase (actualMarkedBridgeScaledEndpoint n z)
  have hf : Measurable f := measurable_actualMarkedBridgeEndpointPhase _
  have hI₁ : Integrable (fun u => actualMarkedBridgeCenteredKernel n u * f u) ρ := by
    refine hg.mono' ((measurable_actualMarkedBridgeCenteredKernel n).mul hf).aestronglyMeasurable ?_
    exact Eventually.of_forall fun u => by
      rw [norm_mul, norm_actualMarkedBridgeEndpointPhase, mul_one]
      exact hgn n hn u
  have hI₂ : Integrable (fun u => actualMarkedBridgeGaussianKernel u * f u) ρ := by
    refine hg.mono' (measurable_actualMarkedBridgeGaussianKernel.mul hf).aestronglyMeasurable ?_
    exact Eventually.of_forall fun u => by
      rw [norm_mul, norm_actualMarkedBridgeEndpointPhase, mul_one]
      exact hgLimit u
  rw [← actualMarkedBridge_scaledFourier_exact hn z]
  change ‖(∫ u, actualMarkedBridgeCenteredKernel n u * f u ∂ρ) -
    (∫ u, actualMarkedBridgeGaussianKernel u * f u ∂ρ)‖ < ε
  rw [← integral_sub hI₁ hI₂]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  have hEq : (∫ u, ‖actualMarkedBridgeCenteredKernel n u * f u -
        actualMarkedBridgeGaussianKernel u * f u‖ ∂ρ) =
      ∫ u, ‖actualMarkedBridgeCenteredKernel n u - actualMarkedBridgeGaussianKernel u‖ ∂ρ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by
      change ‖actualMarkedBridgeCenteredKernel n u * f u -
        actualMarkedBridgeGaussianKernel u * f u‖ =
          ‖actualMarkedBridgeCenteredKernel n u - actualMarkedBridgeGaussianKernel u‖
      rw [← sub_mul, norm_mul, norm_actualMarkedBridgeEndpointPhase, mul_one]
  exact hEq.trans_lt hErr

/-- A single finite constant bounds the rescaled mass of every point of the
original marked bridge, over all positive lengths and both lattice coordinates. -/
theorem actualMarkedBridge_pointMass_uniform_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ z : ℤ × ℤ,
      (n : ℝ) * actualMarkedBridgePointMass n z ≤ C := by
  obtain ⟨g, hg, hgn, _⟩ := actualMarkedBridge_kernels_domination
  let ρ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let P := (2 * Real.pi)^2
  have hP : 0 < P := by dsimp [P]; positivity
  have hGpos (u : ℝ × ℝ) : 0 ≤ g u := (norm_nonneg _).trans (hgn 1 (by decide) u)
  refine ⟨(∫ u, g u ∂ρ) / P, div_nonneg (integral_nonneg hGpos) hP.le, ?_⟩
  intro n hn z
  let F (u : ℝ × ℝ) := actualMarkedBridgeCenteredKernel n u *
    actualMarkedBridgeEndpointPhase (actualMarkedBridgeScaledEndpoint n z) u
  have hNorm (u : ℝ × ℝ) : ‖F u‖ ≤ g u := by
    unfold F
    rw [norm_mul, norm_actualMarkedBridgeEndpointPhase, mul_one]
    exact hgn n hn u
  have hFI : Integrable F ρ := hg.mono'
    ((measurable_actualMarkedBridgeCenteredKernel n).mul
      (measurable_actualMarkedBridgeEndpointPhase _)).aestronglyMeasurable
    (Eventually.of_forall hNorm)
  have hInt : ‖∫ u, F u ∂ρ‖ ≤ ∫ u, g u ∂ρ :=
    (norm_integral_le_integral_norm F).trans (integral_mono hFI.norm hg hNorm)
  have hScale : (∫ u, F u ∂ρ) =
      ((n : ℝ) * actualMarkedBridgePointMass n z) • ((2 * Real.pi : ℂ)^2) :=
    actualMarkedBridge_scaledFourier_exact hn z
  have hPos : 0 ≤ (n : ℝ) * actualMarkedBridgePointMass n z :=
    mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have hCP : ‖(2 * Real.pi : ℂ)^2‖ = P := by
    have hCast : ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by norm_num
    rw [← hCast, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (2 * Real.pi))]
  rw [hScale, norm_smul, Real.norm_eq_abs, abs_of_nonneg hPos, hCP] at hInt
  exact (le_div_iff₀ hP).2 hInt

end WP.V5.Brownian.BC.OrdinaryOffspring
