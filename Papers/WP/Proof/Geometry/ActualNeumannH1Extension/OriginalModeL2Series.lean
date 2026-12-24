import Papers.WP.Proof.Geometry.ActualNeumannH1Extension.ModeL2
import Papers.WP.Proof.Geometry.ActualNeumannH1Extension.InwardModeIntegrals

/-! The genuine original outer function supplies all three L2 mode series
needed for Sobolev completion. Neither the trace nor the Cauchy property is
an added geometric hypothesis. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

theorem original_inward_cell_integrals_summable (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (v : ℝ × ℝ → ℂ) (hv : ContDiff ℝ 1 v)
    (hperiod : ∀ r : ℝ, v (r, 1) = v (r, 0)) :
    let u := inwardFourierProfiles ell R (fun k : ℤ => actualRadialCoefficient v k R)
    Summable (fun k : ℤ => ∫ r in Ioo 0 R, ‖u k r‖ ^ 2) ∧
    Summable (fun k : ℤ => ∫ r in Ioo 0 R, ‖deriv (u k) r‖ ^ 2) ∧
    Summable (fun k : ℤ => ∫ r in Ioo 0 R,
      (2 * Real.pi * |(k : ℝ)|) ^ 2 * ‖u k r‖ ^ 2) := by
  let u := inwardFourierProfiles ell R (fun k : ℤ => actualRadialCoefficient v k R)
  have hu (k : ℤ) : ContDiff ℝ 1 (u k) :=
    contDiff_inwardFourierProfiles ell R hell.ne' _ k
  have hE := (original_inward_energy_series ell R hell hR hsmall v hv hperiod).1
  have htrace := original_trace_coefficients_square_summable v hv R
  refine ⟨Summable.of_nonneg_of_le
    (fun k : ℤ => integral_nonneg (fun r => sq_nonneg _))
    (fun k : ℤ => inwardFourierProfiles_value_integral_le ell R hell hR _ k)
    (htrace.mul_left R), ?_, ?_⟩
  · exact Summable.of_nonneg_of_le (fun k : ℤ => integral_nonneg (fun r => sq_nonneg _))
      (fun k : ℤ => (physicalModeEnergy_controls_cell ell R _ hell hR (u k) (hu k)).1)
      (hE.mul_left ell⁻¹)
  · exact Summable.of_nonneg_of_le
      (fun k : ℤ => integral_nonneg (fun r => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (fun k : ℤ => (physicalModeEnergy_controls_cell ell R _ hell hR (u k) (hu k)).2)
      (hE.mul_left (ell * Real.cosh R))

/-- The original extension has summable L2 series for its value, its actual
radial differential, and its actual angular differential on the same cell. -/
theorem original_inward_L2_mode_series (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (v : ℝ × ℝ → ℂ) (hv : ContDiff ℝ 1 v)
    (hperiod : ∀ r : ℝ, v (r, 1) = v (r, 0)) :
    let u := inwardFourierProfiles ell R (fun k : ℤ => actualRadialCoefficient v k R)
    let hu := fun k : ℤ => contDiff_inwardFourierProfiles ell R hell.ne'
      (fun j => actualRadialCoefficient v j R) k
    Summable (fun k : ℤ => modeL2 0 R k (u k) (hu k).continuous) ∧
    Summable (fun k : ℤ => modeL2 0 R k (deriv (u k)) ((hu k).continuous_deriv le_rfl)) ∧
    Summable (fun k : ℤ => modeL2 0 R k
      (fun r => u k r * ((2 * Real.pi * (k : ℝ) : ℝ) * Complex.I))
      ((hu k).continuous.mul continuous_const)) := by
  let u := inwardFourierProfiles ell R (fun k : ℤ => actualRadialCoefficient v k R)
  have hu (k : ℤ) : ContDiff ℝ 1 (u k) :=
    contDiff_inwardFourierProfiles ell R hell.ne' _ k
  obtain ⟨h0, h1, h2⟩ := original_inward_cell_integrals_summable ell R hell hR hsmall v hv hperiod
  refine ⟨cylinder_modes_summable_L2 0 R u (fun k : ℤ => (hu k).continuous) h0,
    cylinder_modes_summable_L2 0 R _ (fun k : ℤ => (hu k).continuous_deriv le_rfl) h1, ?_⟩
  apply cylinder_modes_summable_L2 0 R _ (fun k : ℤ => (hu k).continuous.mul continuous_const)
  convert h2 using 1
  funext k
  apply integral_congr_ae
  filter_upwards with r
  change ‖u k r * ((2 * Real.pi * (k : ℝ) : ℝ) * Complex.I)‖ ^ 2 =
    (2 * Real.pi * |(k : ℝ)|) ^ 2 * ‖u k r‖ ^ 2
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one, mul_pow, sq_abs]
  ring

end WP.V5.Stage1.FermiCollar
