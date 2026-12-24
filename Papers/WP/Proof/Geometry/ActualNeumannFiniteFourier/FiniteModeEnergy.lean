import Papers.WP.Proof.Geometry.ActualNeumannFiniteFourier.ModeOrthogonality

/-! Exact finite Fourier assembly for the same physical cylinder, including
its zero mode. No orthogonality, Parseval, or extension estimate is assumed. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

def finiteCylinderModes (s : Finset ℤ) (u : ℤ → ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑ k ∈ s, cylinderMode k (u k) p

theorem finiteCylinderModes_radial_derivative (s : Finset ℤ) (u : ℤ → ℝ → ℂ)
    (hu : ∀ k ∈ s, ContDiff ℝ 1 (u k)) (r theta : ℝ) :
    deriv (fun x => finiteCylinderModes s u (x, theta)) r =
      ∑ k ∈ s, deriv (u k) r * circleMode k theta := by
  have h := HasDerivAt.fun_sum (u := s) (fun k hk =>
    (((hu k hk).differentiable (by norm_num)) r).hasDerivAt.mul_const (circleMode k theta))
  simpa only [finiteCylinderModes, cylinderMode] using h.deriv

theorem finiteCylinderModes_angular_derivative (s : Finset ℤ) (u : ℤ → ℝ → ℂ)
    (r theta : ℝ) :
    deriv (fun x => finiteCylinderModes s u (r, x)) theta =
      ∑ k ∈ s, (u k r * ((2 * Real.pi * (k : ℝ) : ℝ) * Complex.I)) * circleMode k theta := by
  have h := HasDerivAt.fun_sum (u := s) (fun k _ =>
    (hasDerivAt_circleMode k theta).const_mul (u k r))
  have hd : deriv (fun x => finiteCylinderModes s u (r, x)) theta =
      ∑ k ∈ s, u k r * (circleMode k theta *
        ((2 * Real.pi * (k : ℝ) : ℝ) * Complex.I)) := by
    simpa only [finiteCylinderModes, cylinderMode] using h.deriv
  rw [hd]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem finite_modes_angular_energy (s : Finset ℤ) (u : ℤ → ℝ → ℂ)
    (hu : ∀ k ∈ s, ContDiff ℝ 1 (u k)) (r : ℝ) :
    (∫ theta in (0 : ℝ)..1,
      ‖deriv (fun x => finiteCylinderModes s u (x, theta)) r‖ ^ 2 +
        ‖deriv (fun x => finiteCylinderModes s u (r, x)) theta‖ ^ 2) =
      ∑ k ∈ s, (‖deriv (u k) r‖ ^ 2 + (2 * Real.pi * |(k : ℝ)|) ^ 2 * ‖u k r‖ ^ 2) := by
  simp_rw [finiteCylinderModes_radial_derivative s u hu,
    finiteCylinderModes_angular_derivative]
  have hi (c : ℤ → ℂ) : IntervalIntegrable
      (fun theta : ℝ => ‖∑ k ∈ s, c k * circleMode k theta‖ ^ 2) volume 0 1 := by
    apply Continuous.intervalIntegrable
    apply Continuous.pow _ 2
    apply Continuous.norm
    exact continuous_finsetSum s fun k _ => continuous_const.mul (continuous_circleMode k)
  rw [intervalIntegral.integral_add (hi _) (hi _),
    finite_circle_modes_parseval, finite_circle_modes_parseval, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one, mul_pow, sq_abs]
  ring

theorem finite_modes_cylinder_energy (s : Finset ℤ) (u : ℤ → ℝ → ℂ)
    (hu : ∀ k ∈ s, ContDiff ℝ 1 (u k)) (T : ℝ) :
    cylinderDirichletEnergy T (finiteCylinderModes s u) =
      ∑ k ∈ s, complexModeEnergy (2 * Real.pi * |(k : ℝ)|) T (u k) := by
  unfold cylinderDirichletEnergy
  have heq : (fun r => ∫ theta in (0 : ℝ)..1,
      ‖deriv (fun x => finiteCylinderModes s u (x, theta)) r‖ ^ 2 +
        ‖deriv (fun x => finiteCylinderModes s u (r, x)) theta‖ ^ 2) =
      fun r => ∑ k ∈ s, (‖deriv (u k) r‖ ^ 2 +
        (2 * Real.pi * |(k : ℝ)|) ^ 2 * ‖u k r‖ ^ 2) := funext (finite_modes_angular_energy s u hu)
  rw [heq, intervalIntegral.integral_finsetSum]
  · rfl
  · intro k hk
    exact (((hu k hk).continuous_deriv le_rfl).norm.pow 2).add
      (((hu k hk).continuous.norm.pow 2).const_mul _ ) |>.intervalIntegrable 0 T

theorem finite_modes_physical_energy (s : Finset ℤ) (u : ℤ → ℝ → ℂ)
    (hu : ∀ k ∈ s, ContDiff ℝ 1 (u k)) (ell lo hi : ℝ) :
    physicalCylinderEnergy ell lo hi (finiteCylinderModes s u) =
      ∑ k ∈ s, physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) lo hi (u k) := by
  have hiang (c : ℤ → ℂ) : IntervalIntegrable
      (fun theta : ℝ => ‖∑ k ∈ s, c k * circleMode k theta‖ ^ 2) volume 0 1 := by
    apply Continuous.intervalIntegrable
    apply Continuous.pow _ 2
    apply Continuous.norm
    exact continuous_finsetSum s fun k _ => continuous_const.mul (continuous_circleMode k)
  have hpoint (r : ℝ) : (∫ theta in (0 : ℝ)..1,
      ell * Real.cosh r * ‖deriv (fun x => finiteCylinderModes s u (x, theta)) r‖ ^ 2 +
        (ell * Real.cosh r)⁻¹ * ‖deriv (fun x => finiteCylinderModes s u (r, x)) theta‖ ^ 2) =
      ∑ k ∈ s, (ell * Real.cosh r * ‖deriv (u k) r‖ ^ 2 +
        (ell * Real.cosh r)⁻¹ * (2 * Real.pi * |(k : ℝ)|) ^ 2 * ‖u k r‖ ^ 2) := by
    simp_rw [finiteCylinderModes_radial_derivative s u hu,
      finiteCylinderModes_angular_derivative]
    rw [intervalIntegral.integral_add ((hiang _).const_mul _) ((hiang _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      finite_circle_modes_parseval, finite_circle_modes_parseval]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, mul_pow, sq_abs]
    ring
  unfold physicalCylinderEnergy physicalModeEnergy
  rw [show (fun r => ∫ theta in (0 : ℝ)..1,
      ell * Real.cosh r * ‖deriv (fun x => finiteCylinderModes s u (x, theta)) r‖ ^ 2 +
        (ell * Real.cosh r)⁻¹ * ‖deriv (fun x => finiteCylinderModes s u (r, x)) theta‖ ^ 2) =
      fun r => ∑ k ∈ s, (ell * Real.cosh r * ‖deriv (u k) r‖ ^ 2 +
        (ell * Real.cosh r)⁻¹ * (2 * Real.pi * |(k : ℝ)|) ^ 2 * ‖u k r‖ ^ 2) from funext hpoint]
  rw [intervalIntegral.integral_finsetSum]
  intro k hk
  have hq : Continuous (fun r : ℝ => (ell * Real.cosh r)⁻¹) := by
    by_cases hell : ell = 0
    · simpa only [hell, zero_mul, inv_zero] using
        (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    · exact continuous_conformal_density ell hell
  exact (((continuous_const.mul Real.continuous_cosh).mul
      (((hu k hk).continuous_deriv le_rfl).norm.pow 2)).add
      ((hq.mul continuous_const).mul ((hu k hk).continuous.norm.pow 2))).intervalIntegrable lo hi

end WP.V5.Stage1.FermiCollar
