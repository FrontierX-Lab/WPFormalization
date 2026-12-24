import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.PhysicalH1TraceBound

/-! The actual angular endpoint mean uses the original period-one measure.
Its estimate is derived from the full H1 trace bound, not a normal field. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem actual_circle_mean_square_le (q : ℝ → ℂ) (hq : MemLp q 2 circleMeasure) :
    ‖∫ theta, q theta ∂circleMeasure‖ ^ 2 ≤ ∫ theta, ‖q theta‖ ^ 2 ∂circleMeasure := by
  let _circleFinite : IsFiniteMeasure circleMeasure := by
    unfold circleMeasure
    infer_instance
  have hnorm : Integrable (fun theta => ‖q theta‖) circleMeasure :=
    (hq.integrable (by norm_num)).norm
  have hsq := (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq
  have hmass : (∫ _theta : ℝ, (1 : ℝ) ∂circleMeasure) = 1 := by
    simp [circleMeasure]
  have hcs := weighted_integral_cauchy circleMeasure (fun _ : ℝ => 1)
    (fun theta => ‖q theta‖) (Filter.Eventually.of_forall fun _ => by norm_num) hnorm
    (by simpa only [one_mul] using hsq) (by simpa only [inv_one] using integrable_const (1 : ℝ))
    (by simpa only [inv_one, hmass] using (show (0 : ℝ) < 1 by norm_num))
  simp only [inv_one, hmass, one_mul] at hcs
  have hnormIntegral := norm_integral_le_integral_norm q (μ := circleMeasure)
  have hn : 0 ≤ ∫ theta, ‖q theta‖ ∂circleMeasure :=
    integral_nonneg fun theta => norm_nonneg (q theta)
  nlinarith [norm_nonneg (∫ theta, q theta ∂circleMeasure)]

theorem actual_H1_endpoint_angular_mean_bound (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (f gx gy : Plane → ℂ) (qL qR : ℝ → ℂ)
    (ht : hasCylinderH1Traces R (R + 1) f gx gy qL qR) :
    (ell * Real.cosh R) * ‖∫ theta, qL theta ∂circleMeasure‖ ^ 2 ≤
      2 * ((∫ p, ell * Real.cosh p.1 * ‖f p‖ ^ 2 ∂cylinderMeasure R (R + 1)) +
        ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂cylinderMeasure R (R + 1)) := by
  have hq := actual_circle_mean_square_le qL ht.2.2.2.2.2.2.2.1
  exact (mul_le_mul_of_nonneg_left hq (mul_pos hell (Real.cosh_pos R)).le).trans
    (actual_H1_physical_unit_trace_bound ell R hell hR f gx gy qL qR ht).1

theorem actual_periodic_weak_H1_endpoint_mean (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (f gx gy : Plane → ℂ) (hw : WeakGradientOn (openCylinder R (R + 1)) f gx gy)
    (hp : cylinderPeriodic f) (hpx : cylinderPeriodic gx) (hpy : cylinderPeriodic gy)
    (hf : MemLp f 2 (cylinderMeasure R (R + 1)))
    (hx : MemLp gx 2 (cylinderMeasure R (R + 1)))
    (hy : MemLp gy 2 (cylinderMeasure R (R + 1))) :
    ∃ qL qR : ℝ → ℂ, hasCylinderH1Traces R (R + 1) f gx gy qL qR ∧
      (ell * Real.cosh R) * ‖∫ theta, qL theta ∂circleMeasure‖ ^ 2 ≤
        2 * ((∫ p, ell * Real.cosh p.1 * ‖f p‖ ^ 2 ∂cylinderMeasure R (R + 1)) +
          ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂cylinderMeasure R (R + 1)) := by
  obtain ⟨qL, qR, ht⟩ := ApprovedClassical.cylinder_h1_density R (R + 1) (by linarith)
    f gx gy hw hp hpx hpy hf hx hy
  exact ⟨qL, qR, ht, actual_H1_endpoint_angular_mean_bound ell R hell hR f gx gy qL qR ht⟩

end WP.V5.Stage1.FermiCollar
