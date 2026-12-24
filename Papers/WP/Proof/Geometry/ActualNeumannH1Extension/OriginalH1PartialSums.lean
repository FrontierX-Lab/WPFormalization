import Papers.WP.Proof.Geometry.ActualNeumannH1Extension.OriginalModeL2Series
import Papers.WP.Proof.Geometry.ActualNeumannH1Extension.ModePartialSums
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedCylinderH1Trace

/-! The original outer function, not a prescribed Fourier coefficient model,
produces the smooth periodic H1-Cauchy sequence consumed by the single
approved local Sobolev completion theorem. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

def originalInwardSequence (ell R : ℝ) (v : ℝ × ℝ → ℂ) (n : ℕ) : ℝ × ℝ → ℂ :=
  finiteCylinderModes (symmetricModeCutoff n)
    (inwardFourierProfiles ell R (fun k => actualRadialCoefficient v k R))

theorem originalInwardSequence_smooth (ell R : ℝ) (hell : ell ≠ 0)
    (v : ℝ × ℝ → ℂ) : smoothCylinderSequence (originalInwardSequence ell R v) := by
  intro n
  refine ⟨contDiff_finiteCylinderModes _ _
    (fun k => contDiff_inwardFourierProfiles ell R hell _ k), ?_⟩
  intro r theta
  unfold originalInwardSequence finiteCylinderModes cylinderMode
  apply Finset.sum_congr rfl
  intro k _
  rw [circleMode_periodic k theta]

theorem originalInwardSequence_DX (ell R : ℝ) (hell : ell ≠ 0)
    (v : ℝ × ℝ → ℂ) (n : ℕ) :
    cylinderDX (originalInwardSequence ell R v n) =
      finiteCylinderModes (symmetricModeCutoff n) (fun k => deriv
        (inwardFourierProfiles ell R (fun j => actualRadialCoefficient v j R) k)) := by
  funext p
  rcases p with ⟨r, theta⟩
  rw [cylinderDX, ← original_radial_slice_deriv _
    (originalInwardSequence_smooth ell R hell v n).1]
  exact finiteCylinderModes_radial_derivative _ _
    (fun k _ => contDiff_inwardFourierProfiles ell R hell _ k) r theta

theorem originalInwardSequence_DY (ell R : ℝ) (hell : ell ≠ 0)
    (v : ℝ × ℝ → ℂ) (n : ℕ) :
    cylinderDY (originalInwardSequence ell R v n) =
      finiteCylinderModes (symmetricModeCutoff n) (fun k r =>
        inwardFourierProfiles ell R (fun j => actualRadialCoefficient v j R) k r *
          ((2 * Real.pi * (k : ℝ) : ℝ) * Complex.I)) := by
  funext p
  rcases p with ⟨r, theta⟩
  rw [cylinderDY, ← original_angular_slice_deriv _
    (originalInwardSequence_smooth ell R hell v n).1]
  exact finiteCylinderModes_angular_derivative _ _ r theta

theorem originalInwardSequence_trace (ell R : ℝ) (v : ℝ × ℝ → ℂ) (n : ℕ) (theta : ℝ) :
    originalInwardSequence ell R v n (R, theta) =
      actualCircleProjection (symmetricModeCutoff n) (fun t => v (R, t)) theta := by
  unfold originalInwardSequence finiteCylinderModes cylinderMode actualCircleProjection
  apply Finset.sum_congr rfl
  intro k _
  rw [inwardFourierProfiles_matching_trace]
  rfl

theorem originalInwardSequence_original_trace_converges (ell R : ℝ)
    (v : ℝ × ℝ → ℂ) (hv : Continuous v) :
    cylinderTraceConverges R (originalInwardSequence ell R v) (fun theta => v (R, theta)) := by
  have ht := (actualCircleProjection_eLpNorm_tendsto_zero (fun theta => v (R, theta))
    (hv.comp (continuous_const.prodMk continuous_id))).comp symmetricModeCutoff_exhaustive
  simpa only [Function.comp_def, cylinderTraceConverges, circleMeasure,
    originalInwardSequence_trace] using ht

/-- Genuine three-component H1 Cauchy control for the original coefficients.
The only smallness is the original physical outer-strip circumference. -/
theorem originalInwardSequence_H1_cauchy (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (v : ℝ × ℝ → ℂ) (hv : ContDiff ℝ 1 v)
    (hperiod : ∀ r : ℝ, v (r, 1) = v (r, 0)) :
    cylinderH1Cauchy 0 R (originalInwardSequence ell R v) := by
  obtain ⟨h0, h1, h2⟩ := original_inward_L2_mode_series ell R hell hR hsmall v hv hperiod
  let u := inwardFourierProfiles ell R (fun k => actualRadialCoefficient v k R)
  have hu (k : ℤ) : ContDiff ℝ 1 (u k) :=
    contDiff_inwardFourierProfiles ell R hell.ne' _ k
  intro epsilon heps
  have hthird : 0 < epsilon / 3 := by positivity
  obtain ⟨N0, H0⟩ := finiteCylinderModes_eLpNorm_cauchy 0 R u
    (fun k => (hu k).continuous) h0 (epsilon / 3) hthird
  obtain ⟨N1, H1⟩ := finiteCylinderModes_eLpNorm_cauchy 0 R (fun k => deriv (u k))
    (fun k => (hu k).continuous_deriv le_rfl) h1 (epsilon / 3) hthird
  obtain ⟨N2, H2⟩ := finiteCylinderModes_eLpNorm_cauchy 0 R
    (fun k r => u k r * ((2 * Real.pi * (k : ℝ) : ℝ) * Complex.I))
    (fun k => (hu k).continuous.mul continuous_const) h2 (epsilon / 3) hthird
  refine ⟨max N0 (max N1 N2), ?_⟩
  intro m n hm hn
  have h0mn := H0 m n ((le_max_left _ _).trans hm) ((le_max_left _ _).trans hn)
  have h1mn := H1 m n ((le_max_left _ _).trans ((le_max_right _ _).trans hm))
    ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have h2mn := H2 m n ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hsum := ENNReal.add_lt_add (ENNReal.add_lt_add h0mn h1mn) h2mn
  have hsplit : ENNReal.ofReal (epsilon / 3) + ENNReal.ofReal (epsilon / 3) +
      ENNReal.ofReal (epsilon / 3) = ENNReal.ofReal epsilon := by
    rw [← ENNReal.ofReal_add hthird.le hthird.le,
      ← ENNReal.ofReal_add (add_nonneg hthird.le hthird.le) hthird.le]
    congr 1
    ring
  rw [hsplit] at hsum
  unfold cylinderH1Distance
  rw [originalInwardSequence_DX ell R hell.ne' v m,
    originalInwardSequence_DX ell R hell.ne' v n,
    originalInwardSequence_DY ell R hell.ne' v m,
    originalInwardSequence_DY ell R hell.ne' v n]
  simpa only [cylinderMeasure, cylinderCell, modeCellMeasure, originalInwardSequence, u]
    using hsum

end WP.V5.Stage1.FermiCollar
