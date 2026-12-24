import Papers.WP.Proof.Spectral.ActualCuspDenseWaist.JacobianPlanarDensity

/-! The literal critical cap/Bessel density is a measurable bounded
multiplier on each physical length box. Integrable Jacobian tests give
actual finite critical integrals, including the heat repetition weight. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set MeasureTheory
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseWaist
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit

lemma critical_density_box_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P) (R : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ L ∈ Icc (0 : ℝ) R, ‖criticalPlanarDensity P G L‖ ≤ D := by
  obtain ⟨B, hB, hb⟩ := boundaryFactor_uniform_compact_bound R
  obtain ⟨M, hM, hm⟩ := WP.V5.Stage1.OrbitalEndpoint.cap_closed_box_bound P G R
  have hden : 0 < (2 * Real.pi ^ 2) * xCritical :=
    mul_pos (by positivity) Analysis.xCritical_pos_parameter
  refine ⟨B * M / ((2 * Real.pi ^ 2) * xCritical), div_pos (mul_pos hB (by linarith)) hden, ?_⟩
  intro L hL
  unfold criticalPlanarDensity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, abs_mul,
    abs_of_pos (boundaryFactor_pos _ _)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (hb y₀ ⟨y₀_pos.le, le_rfl⟩ L hL)
      (hm xCritical ⟨Analysis.xCritical_pos_parameter.le, le_rfl⟩ L hL)
      (abs_nonneg _) hB.le) hden.le

lemma critical_jacobian_test_integrable (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P)
    (R : ℝ) (f : ℝ → ℝ) (hJac : IntegrableOn (fun L => f L * L) (Icc (0 : ℝ) R)) :
    IntegrableOn (fun L => f L * L * criticalPlanarDensity P G L) (Icc (0 : ℝ) R) := by
  have hb : Continuous (fun L : ℝ => boundaryFactor y₀ L) := by
    simpa only [Function.comp_def, id] using boundaryFactor_joint_continuous.comp
      ((continuous_const : Continuous (fun _ : ℝ => (⟨y₀, ⟨y₀_pos.le, le_rfl⟩⟩ :
        Icc (0 : ℝ) y₀))).prodMk continuous_id)
  have hm : Measurable (fun L : ℝ => boundaryFactor y₀ L *
      (planarCapSeries P G (max L 0) xCritical).re / ((2 * Real.pi ^ 2) * xCritical)) :=
    (hb.measurable.mul (WP.V5.Stage1.OrbitalEndpoint.cap_closed_clipped_measurable P G
      xCritical ⟨Analysis.xCritical_pos_parameter.le, le_rfl⟩)).div_const _
  have hmc : AEStronglyMeasurable (criticalPlanarDensity P G)
      (volume.restrict (Icc (0 : ℝ) R)) := by
    apply hm.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
    simp only [criticalPlanarDensity, max_eq_left hL.1]
  obtain ⟨D, _, hd⟩ := critical_density_box_bound P G R
  apply Integrable.mono' (hJac.norm.mul_const D) (hJac.aestronglyMeasurable.mul hmc)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
  change ‖(f L * L) * criticalPlanarDensity P G L‖ ≤ ‖f L * L‖ * D
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hd L hL) (norm_nonneg (f L * L))

end WP.V5.Stage1.RegularizedHeat.CuspDenseWaist
