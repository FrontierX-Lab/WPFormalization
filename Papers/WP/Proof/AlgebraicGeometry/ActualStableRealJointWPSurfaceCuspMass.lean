import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceAtom

/-! The inverse-square cusp scale controls the logarithmic remainder. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian MeasureTheory
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open Physical.Liouville Physical.Liouville.Puncture Physical.Boundary
open Physical.Holonomy.Goldman.Periods.Filling
open Plane

namespace Surface.Genus
variable {f g w : ℂ → ℝ} {z : ℂ} {r : ℝ}

theorem log_integrable (s : ℝ) : IntegrableOn logSquare (ball (0 : ℂ) s) := by
  have he : logSquare = fun z : ℂ => 2 * Real.log ‖z‖ := funext log_square
  rw [he]
  refine (integrableOn_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun y => 2 * Real.log y)).mpr ?_
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
  have hc : Continuous (fun y : ℝ => y * (2 * Real.log y)) := by
    simp_rw [mul_left_comm _ (2 : ℝ)]
    exact continuous_const.mul Real.continuous_mul_log
  exact (hc.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := s))).mono_set
    Ioo_subset_Icc_self

theorem cusp_integrable (hr : 0 < r) (h : CompleteDisk r f) :
    (∃ s > 0, IntegrableOn (fun z => (radialScale z)⁻¹ * (-f z - logSquare z)) (ball 0 s)) ∧
    (∃ s > 0, IntegrableOn (fun z => Real.exp (f z)) (ball 0 s)) := by
  constructor
  · refine dominated_mass (control_integrable hr h) ?_
    have hc : Continuous radialScale := (Real.continuous_mul_log.comp continuous_norm).pow 2
    filter_upwards [scale_comparison h.1, closedBall_mem_nhds (0 : ℂ) hr] with z hz ht hn
    have ha := (h.2 z ht hn).1.continuousAt
    have hp := (hz hn).1
    refine ⟨(hc.continuousAt.inv₀ hp.ne').mul (ha.neg.sub
      (log_square_smooth hn).continuousAt), ?_⟩
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), log_square]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
      (zero_le_one.trans (cost_ge z))
  obtain ⟨s, hs, _, hf⟩ := joint_integrable hr h
  refine dominated_mass ⟨s, hs, hf.mono_set ball_subset_closedBall⟩ ?_
  filter_upwards [closedBall_mem_nhds (0 : ℂ) hr] with z hz hn
  refine ⟨(h.2 z hz hn).1.continuousAt.rexp, ?_⟩
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.mul_apply, areaControl, logControl]
  nlinarith [Real.exp_pos (f z), norm_nonneg (-f z - 2 * Real.log ‖z‖)]

end Surface.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
