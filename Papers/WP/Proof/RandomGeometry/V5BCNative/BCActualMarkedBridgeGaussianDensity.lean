import Math.Analysis.GaussianFourier
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeUniformLocalLimit

/-! The uniform original marked bridge local limit in explicit covariance coordinates. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set

open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private theorem integral_sheared_mul (F G : ℝ → ℂ) (k : ℝ)
    (hF : Integrable F) (hG : Integrable G)
    (hFm : Measurable F) (hGm : Measurable G) :
    (∫ u : ℝ × ℝ, F (u.1 + k * u.2) * G u.2
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
      (∫ t, F t) * (∫ s, G s) := by
  let H (u : ℝ × ℝ) := F (u.1 + k * u.2) * G u.2
  have hHmeas : Measurable H := by
    unfold H
    exact (hFm.comp (by fun_prop)).mul (hGm.comp measurable_snd)
  have hH : Integrable H ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    apply (integrable_prod_iff' hHmeas.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall fun s => ?_, ?_⟩
    · exact ((measurePreserving_add_right volume (k * s)).integrable_comp_of_integrable
        hF).mul_const (G s)
    · have hSection (s : ℝ) : (∫ t : ℝ, ‖H (t, s)‖) = (∫ t : ℝ, ‖F t‖) * ‖G s‖ := by
        simp only [H, norm_mul, integral_mul_const]
        rw [integral_add_right_eq_self (fun t : ℝ => ‖F t‖)]
      simp_rw [hSection]
      exact hG.norm.const_mul _
  change (∫ u, H u ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) = _
  rw [integral_prod_symm H hH]
  have hInner (s : ℝ) : (∫ t : ℝ, H (t, s)) = (∫ t, F t) * G s := by
    simp only [H, integral_mul_const, integral_add_right_eq_self F]
  simp_rw [hInner, integral_const_mul]

private def gaussianFourierFactor (a d t : ℝ) : ℂ :=
  Complex.exp (-(d : ℂ) * (t : ℂ) * Complex.I) * Complex.exp (-(a : ℂ) / 2 * (t : ℂ)^2)

private theorem measurable_gaussianFourierFactor (a d : ℝ) :
    Measurable (gaussianFourierFactor a d) := by
  unfold gaussianFourierFactor
  fun_prop

private theorem integrable_gaussianFourierFactor (a d : ℝ) (ha : 0 < a) :
    Integrable (gaussianFourierFactor a d) := by
  have hB := integrable_exp_neg_mul_sq (half_pos ha)
  refine hB.mono' (measurable_gaussianFourierFactor a d).aestronglyMeasurable ?_
  refine Eventually.of_forall fun t => ?_
  have hPhase : ‖Complex.exp (-(d : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hCast : -(a : ℂ) / 2 * (t : ℂ)^2 = (((-(a / 2) * t^2 : ℝ)) : ℂ) := by
    push_cast
    ring
  simp only [gaussianFourierFactor, norm_mul, hPhase, one_mul, hCast, Complex.norm_exp,
    Complex.ofReal_re, le_refl]

/-- The ordinary marked bridge's centered Gaussian density at both actual
scaled endpoint coordinates. -/
def actualMarkedBridgeGaussianDensity (d : ℝ × ℝ) : ℝ :=
  let A := actualBCMarkedProjectionVariance (1, 0)
  let D := actualBCMarkedCovarianceDeterminant
  let V := D / A
  let K := actualBCMarkedCrossCovariance / A
  Real.exp (-d.1^2 / (2 * A) - (d.2 - K * d.1)^2 / (2 * V)) /
    (2 * Real.pi * Real.sqrt D)

/-- The two-coordinate Fourier transform of the exact marked covariance
evaluates to its normalized Gaussian density. -/
theorem actualMarkedBridge_gaussianFourier_eq_density (d : ℝ × ℝ) :
    (∫ u, actualMarkedBridgeGaussianKernel u * actualMarkedBridgeEndpointPhase d u
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
      (((2 * Real.pi)^2 * actualMarkedBridgeGaussianDensity d : ℝ) : ℂ) := by
  let A := actualBCMarkedProjectionVariance (1, 0)
  let D := actualBCMarkedCovarianceDeterminant
  let V := D / A
  let K := actualBCMarkedCrossCovariance / A
  let P : ℝ := 2 * Real.pi
  let e := d.2 - K * d.1
  have hA : 0 < A := actualBCMarkedProjectionVariance_pos _ (Or.inl one_ne_zero)
  have hD : 0 < D := actualBCMarkedCovarianceDeterminant_pos
  have hV : 0 < V := div_pos hD hA
  have hP : 0 < P := by dsimp [P]; positivity
  have hFn (u : ℝ × ℝ) :
      actualMarkedBridgeGaussianKernel u * actualMarkedBridgeEndpointPhase d u =
        gaussianFourierFactor A d.1 (u.1 + K * u.2) * gaussianFourierFactor V e u.2 := by
    rcases u with ⟨r, s⟩
    unfold actualMarkedBridgeGaussianKernel actualMarkedBridgeEndpointPhase gaussianFourierFactor
    rw [actualBCMarkedProjectionVariance_complete_sq]
    simp only [← Complex.exp_add]
    dsimp [A, V, K, e]
    congr 1
    push_cast
    ring
  simp_rw [hFn]
  rw [integral_sheared_mul _ _ K (integrable_gaussianFourierFactor A d.1 hA)
    (integrable_gaussianFourierFactor V e hV) (measurable_gaussianFourierFactor A d.1)
    (measurable_gaussianFourierFactor V e)]
  have hI (v q : ℝ) (hv : 0 < v) :
      (∫ t : ℝ, gaussianFourierFactor v q t) =
        ((P * (Real.exp (-q^2 / (2 * v)) / Real.sqrt (P * v)) : ℝ) : ℂ) := by
    have h := WP.Analysis.gaussian_fourier_normalized v q hv
    change (P : ℂ)⁻¹ * (∫ t : ℝ, gaussianFourierFactor v q t) = _ at h
    have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    have heq := congrArg (fun w : ℂ => (P : ℂ) * w) h
    rw [← mul_assoc, mul_inv_cancel₀ hPC, one_mul] at heq
    simpa only [Complex.ofReal_mul] using heq
  rw [hI A d.1 hA, hI V e hV, ← Complex.ofReal_mul]
  have hSqrt : Real.sqrt (P * A) * Real.sqrt (P * V) = P * Real.sqrt D := by
    rw [← Real.sqrt_mul (mul_nonneg hP.le hA.le)]
    have hArg : P * A * (P * V) = P^2 * D := by
      dsimp [V]
      field_simp [hA.ne']
    rw [hArg, Real.sqrt_mul (sq_nonneg P), Real.sqrt_sq hP.le]
  congr 1
  change (P * (Real.exp (-d.1^2 / (2 * A)) / Real.sqrt (P * A))) *
      (P * (Real.exp (-e^2 / (2 * V)) / Real.sqrt (P * V))) =
    P^2 * (Real.exp (-d.1^2 / (2 * A) - e^2 / (2 * V)) / (P * Real.sqrt D))
  calc
    _ = P^2 * (Real.exp (-d.1^2 / (2 * A)) * Real.exp (-e^2 / (2 * V)) /
        (Real.sqrt (P * A) * Real.sqrt (P * V))) := by
      rw [mul_div_mul_comm]
      ring
    _ = _ := by rw [hSqrt, ← Real.exp_add, sub_eq_add_neg, ← neg_div]

/-- Uniform real local limit at every actual two-dimensional lattice
endpoint of the original marked bridge. -/
theorem actualMarkedBridge_uniform_gaussian_limit (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℤ × ℤ,
      |(n : ℝ) * actualMarkedBridgePointMass n z -
        actualMarkedBridgeGaussianDensity (actualMarkedBridgeScaledEndpoint n z)| < ε := by
  let P : ℝ := (2 * Real.pi)^2
  have hP : 0 < P := by dsimp [P]; positivity
  have hCast : (P : ℂ) = (2 * Real.pi : ℂ)^2 := by dsimp [P]; push_cast; rfl
  filter_upwards [actualMarkedBridge_uniform_gaussian_fourier (P * ε) (mul_pos hP hε)] with n hn
  intro z
  have h := hn z
  rw [actualMarkedBridge_gaussianFourier_eq_density, ← hCast] at h
  have hRe : ‖((n : ℝ) * actualMarkedBridgePointMass n z) • (P : ℂ) -
      ((P * actualMarkedBridgeGaussianDensity (actualMarkedBridgeScaledEndpoint n z) : ℝ) : ℂ)‖ =
        P * |(n : ℝ) * actualMarkedBridgePointMass n z -
          actualMarkedBridgeGaussianDensity (actualMarkedBridgeScaledEndpoint n z)| := by
    rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    rw [show (n : ℝ) * actualMarkedBridgePointMass n z * P -
      P * actualMarkedBridgeGaussianDensity (actualMarkedBridgeScaledEndpoint n z) =
        P * ((n : ℝ) * actualMarkedBridgePointMass n z -
          actualMarkedBridgeGaussianDensity (actualMarkedBridgeScaledEndpoint n z)) by ring,
      abs_mul, abs_of_pos hP]
  rw [hRe] at h
  exact (mul_lt_mul_iff_of_pos_left hP).1 h

end WP.V5.Brownian.BC.OrdinaryOffspring
