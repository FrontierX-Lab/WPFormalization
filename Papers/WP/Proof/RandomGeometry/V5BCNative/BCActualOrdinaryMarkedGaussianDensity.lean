import Math.Analysis.GaussianFourier
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedCovariance
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedLocalLimit

/-! Gaussian density for the original joint ordinary-tree length and physical leaf count. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set

open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private theorem shearedGaussianFourierIntegral (a v k d : ℝ) (ha : 0 < a) (hv : 0 < v) :
    (∫ u : ℝ × ℝ, (((Real.exp (-a / 2 * (u.1 + k * u.2)^2) *
        Real.exp (-v / 2 * u.2^2) : ℝ) : ℂ)) *
        Complex.exp (-(d : ℂ) * (u.2 : ℂ) * Complex.I)
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
      ((Real.sqrt (Real.pi / (a / 2)) : ℝ) : ℂ) *
        ∫ s : ℝ, Complex.exp (-(d : ℂ) * (s : ℂ) * Complex.I) *
          Complex.exp (-(v : ℂ) / 2 * (s : ℂ)^2) := by
  let F : ℝ → ℝ := fun t => Real.exp (-a / 2 * t^2)
  let G : ℝ → ℂ := fun s => (Real.exp (-v / 2 * s^2) : ℂ) *
    Complex.exp (-(d : ℂ) * (s : ℂ) * Complex.I)
  have hF : Integrable F := by
    simpa only [F, neg_div] using integrable_exp_neg_mul_sq (half_pos ha)
  have hGnorm (s : ℝ) : ‖G s‖ = Real.exp (-v / 2 * s^2) := by
    have hPhase : ‖Complex.exp (-(d : ℂ) * (s : ℂ) * Complex.I)‖ = 1 := by
      simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), hPhase, mul_one]
  have hFnorm (s t : ℝ) : ‖(F (t + k * s) : ℂ)‖ = F (t + k * s) := by
    simp only [Complex.norm_real, Real.norm_eq_abs, F, abs_of_pos (Real.exp_pos _)]
  have hFint : (∫ t, F t) = Real.sqrt (Real.pi / (a / 2)) := by
    simpa only [F, neg_div] using integral_gaussian (a / 2)
  have hShift (s : ℝ) : Integrable (fun t => F (t + k * s)) :=
    (measurePreserving_add_right volume (k * s)).integrable_comp_of_integrable hF
  let H : ℝ × ℝ → ℂ := fun u => (F (u.1 + k * u.2) : ℂ) * G u.2
  have hHmeas : Measurable H := by
    unfold H F G
    fun_prop
  have hH : Integrable H ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    apply (integrable_prod_iff' hHmeas.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall fun s => ((hShift s).ofReal).mul_const (G s), ?_⟩
    have hSection (s : ℝ) :
        (∫ t : ℝ, ‖H (t, s)‖) = Real.sqrt (Real.pi / (a / 2)) *
          Real.exp (-v / 2 * s^2) := by
      simp only [H, norm_mul, hFnorm, hGnorm, integral_mul_const,
        integral_add_right_eq_self F, hFint]
    simp_rw [hSection]
    simpa only [neg_div] using (integrable_exp_neg_mul_sq (half_pos hv)).const_mul
      (Real.sqrt (Real.pi / (a / 2)))
  change (∫ u : ℝ × ℝ, _ ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) = _
  have hSep (u : ℝ × ℝ) : (((Real.exp (-a / 2 * (u.1 + k * u.2)^2) *
        Real.exp (-v / 2 * u.2^2) : ℝ) : ℂ)) *
        Complex.exp (-(d : ℂ) * (u.2 : ℂ) * Complex.I) = H u := by
    simp only [H, F, G, Complex.ofReal_mul, mul_assoc]
  simp_rw [hSep]
  rw [integral_prod_symm H hH]
  have hInner (s : ℝ) : (∫ t : ℝ, H (t, s)) =
      ((Real.sqrt (Real.pi / (a / 2)) : ℝ) : ℂ) * G s := by
    simp only [H, integral_mul_const, integral_complex_ofReal,
      integral_add_right_eq_self F, hFint]
  simp_rw [hInner]
  rw [integral_const_mul]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  have hExp (t : ℝ) : ((-v / 2 * t^2 : ℝ) : ℂ) = -(v : ℂ) / 2 * (t : ℂ)^2 := by
    push_cast
    ring
  simp only [G, Complex.ofReal_exp, hExp]
  exact mul_comm _ _

/-- The centered Fourier integral of the original marked increment is the
Gaussian density of its actual nonsingular covariance, evaluated at ((0,d)). -/
theorem actualBCMarkedGaussian_density (d : ℝ) :
    ((∫ u : ℝ × ℝ, Complex.exp (-(actualBCMarkedProjectionVariance u : ℂ) / 2) *
          Complex.exp ((-(d * u.2 : ℝ) : ℂ) * Complex.I)
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))).re) / (2 * Real.pi)^2 =
      Real.exp (-d^2 * actualBCMarkedProjectionVariance (1, 0) /
        (2 * actualBCMarkedCovarianceDeterminant)) /
        (2 * Real.pi * Real.sqrt actualBCMarkedCovarianceDeterminant) := by
  let A := actualBCMarkedProjectionVariance (1, 0)
  let D := actualBCMarkedCovarianceDeterminant
  let V := D / A
  let K := actualBCMarkedCrossCovariance / A
  let P : ℝ := 2 * Real.pi
  have hA : 0 < A := actualBCMarkedProjectionVariance_pos _ (Or.inl one_ne_zero)
  have hD : 0 < D := actualBCMarkedCovarianceDeterminant_pos
  have hV : 0 < V := div_pos hD hA
  have hP : 0 < P := by dsimp [P]; positivity
  have hFn (u : ℝ × ℝ) :
      Complex.exp (-(actualBCMarkedProjectionVariance u : ℂ) / 2) *
          Complex.exp ((-(d * u.2 : ℝ) : ℂ) * Complex.I) =
      ((Real.exp (-A / 2 * (u.1 + K * u.2)^2) *
        Real.exp (-V / 2 * u.2^2) : ℝ) : ℂ) *
          Complex.exp (-(d : ℂ) * (u.2 : ℂ) * Complex.I) := by
    rcases u with ⟨r, s⟩
    rw [actualBCMarkedProjectionVariance_complete_sq]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, ← Complex.exp_add]
    dsimp [A, V, K]
    congr 2 <;> push_cast <;> ring
  let J := ∫ s : ℝ, Complex.exp (-(d : ℂ) * (s : ℂ) * Complex.I) *
    Complex.exp (-(V : ℂ) / 2 * (s : ℂ)^2)
  have hJ : ((P : ℂ)⁻¹ * J) =
      ((Real.exp (-d^2 / (2 * V)) / Real.sqrt (P * V) : ℝ) : ℂ) :=
    WP.Analysis.gaussian_fourier_normalized V d hV
  have hJreal : J.re / P = Real.exp (-d^2 / (2 * V)) / Real.sqrt (P * V) := by
    have h := congrArg Complex.re hJ
    simpa only [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, div_eq_inv_mul] using h
  have hSquare : Real.sqrt (Real.pi / (A / 2)) / P =
      1 / Real.sqrt (P * A) := by
    have hS : 0 < Real.sqrt (P * A) := Real.sqrt_pos.2 (mul_pos hP hA)
    apply (div_eq_div_iff hP.ne' hS.ne').2
    rw [one_mul, ← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / (A / 2))]
    have hArg : Real.pi / (A / 2) * (P * A) = P^2 := by
      dsimp [P]
      field_simp [hA.ne']
    rw [hArg, Real.sqrt_sq hP.le]
  have hProduct : Real.sqrt (P * A) * Real.sqrt (P * V) = P * Real.sqrt D := by
    rw [← Real.sqrt_mul (mul_nonneg hP.le hA.le)]
    have hArg : P * A * (P * V) = P^2 * D := by
      dsimp [V]
      field_simp [hA.ne']
    rw [hArg, Real.sqrt_mul (sq_nonneg P), Real.sqrt_sq hP.le]
  have hExp : -d^2 / (2 * V) = -d^2 * A / (2 * D) := by
    dsimp [V]
    field_simp [hA.ne', hD.ne']
  simp_rw [hFn]
  rw [shearedGaussianFourierIntegral A V K d hA hV]
  change (((Real.sqrt (Real.pi / (A / 2)) : ℝ) : ℂ) * J).re / P^2 =
    Real.exp (-d^2 * A / (2 * D)) / (P * Real.sqrt D)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    Real.sqrt (Real.pi / (A / 2)) * J.re / P^2 =
        (Real.sqrt (Real.pi / (A / 2)) / P) * (J.re / P) := by
      rw [pow_two, mul_div_mul_comm]
    _ = Real.exp (-d^2 / (2 * V)) / (Real.sqrt (P * A) * Real.sqrt (P * V)) := by
      rw [hSquare, hJreal, ← mul_div_mul_comm, one_mul]
    _ = _ := by rw [hProduct, hExp]

/-- A point local limit for the original angular tree, at its actual physical
leaf count and traversal length. -/
theorem originalOrdinaryMarked_length_leaves_gaussian_limit (leaves : ℕ → ℕ) (d : ℝ)
    (hResidual : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹ *
      ordinaryMarkedLeafResidual n (leaves n)) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (n : ℝ)^2 * (criticalTreeMeasure (Real.pi / 2)).real
      {t | (ordinaryMarkedWordReadout t).length = n ∧ t.1.numLeaves = leaves n}) atTop
      (𝓝 (Real.exp (-d^2 * actualBCMarkedProjectionVariance (1, 0) /
        (2 * actualBCMarkedCovarianceDeterminant)) /
        (2 * Real.pi * Real.sqrt actualBCMarkedCovarianceDeterminant))) := by
  simpa only [actualBCMarkedGaussian_density d] using
    originalOrdinaryMarked_length_leaves_local_limit leaves d hResidual

end WP.V5.Brownian.BC.OrdinaryOffspring
