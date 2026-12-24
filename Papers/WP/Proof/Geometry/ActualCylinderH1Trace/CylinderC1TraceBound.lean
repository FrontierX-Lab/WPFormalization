import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.UnitIntervalTraceBound

/-! The period-one rectangle trace estimate is proved by applying the true
one-dimensional bound at EVERY angular coordinate and then using Fubini. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem continuous_integrable_cylinder (lo hi : ℝ) (f : Plane → ℝ) (hf : Continuous f) :
    Integrable f (cylinderMeasure lo hi) :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _))

theorem C1_cylinder_boundary_trace_bound (a : ℝ) (v : Plane → ℂ) (hv : ContDiff ℝ 1 v) :
    (∫ theta, ‖v (a, theta)‖ ^ 2 ∂circleMeasure) ≤
      2 * ((∫ p, ‖cylinderDX v p‖ ^ 2 ∂cylinderMeasure a (a + 1)) +
        ∫ p, ‖v p‖ ^ 2 ∂cylinderMeasure a (a + 1)) ∧
    (∫ theta, ‖v (a + 1, theta)‖ ^ 2 ∂circleMeasure) ≤
      2 * ((∫ p, ‖cylinderDX v p‖ ^ 2 ∂cylinderMeasure a (a + 1)) +
        ∫ p, ‖v p‖ ^ 2 ∂cylinderMeasure a (a + 1)) := by
  let _circleSFinite : SFinite circleMeasure := by
    unfold circleMeasure
    infer_instance
  let D : Plane → ℝ := fun p => ‖cylinderDX v p‖ ^ 2 + ‖v p‖ ^ 2
  have hx : Continuous (cylinderDX v) :=
    (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDI := continuous_integrable_cylinder a (a + 1) D
    ((hx.norm.pow 2).add (hv.continuous.norm.pow 2))
  have hprod : Integrable D
      ((volume.restrict (Ioo a (a + 1))).prod circleMeasure) := by
    simpa only [cylinderMeasure, cylinderCell, circleMeasure, Measure.volume_eq_prod,
      Measure.prod_restrict] using hDI
  have hinner : Integrable (fun theta => ∫ r in Ioo a (a + 1), D (r, theta)) circleMeasure :=
    hprod.integral_prod_right
  have htr (x : ℝ) : Integrable (fun theta => ‖v (x, theta)‖ ^ 2) circleMeasure :=
    ((hv.continuous.comp (continuous_const.prodMk continuous_id)).norm.pow 2).continuousOn
      |>.integrableOn_compact isCompact_Icc
  have henergy : (∫ theta, (∫ r in Ioo a (a + 1), D (r, theta)) ∂circleMeasure) =
      (∫ p, ‖cylinderDX v p‖ ^ 2 ∂cylinderMeasure a (a + 1)) +
        ∫ p, ‖v p‖ ^ 2 ∂cylinderMeasure a (a + 1) := by
    rw [← integral_prod_symm D hprod]
    rw [circleMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    change (∫ p, D p ∂cylinderMeasure a (a + 1)) = _
    exact integral_add (continuous_integrable_cylinder a (a + 1) _ (hx.norm.pow 2))
      (continuous_integrable_cylinder a (a + 1) _ (hv.continuous.norm.pow 2))
  have hpoint (theta : ℝ) :
      ‖v (a, theta)‖ ^ 2 ≤ 2 * ∫ r in Ioo a (a + 1), D (r, theta) ∧
      ‖v (a + 1, theta)‖ ^ 2 ≤ 2 * ∫ r in Ioo a (a + 1), D (r, theta) := by
    have hcurve : ContDiff ℝ 1 (fun r : ℝ => v (r, theta)) :=
      hv.comp (contDiff_id.prodMk contDiff_const)
    have hl := C1_unit_left_trace_bound a (fun r => v (r, theta)) hcurve
    have hr := C1_unit_right_trace_bound a (fun r => v (r, theta)) hcurve
    simp_rw [original_radial_slice_deriv v hv] at hl hr
    have he : (∫ r in Ioo a (a + 1), D (r, theta)) =
        ∫ r in a..a + 1, ‖fderiv ℝ v (r, theta) (1, 0)‖ ^ 2 + ‖v (r, theta)‖ ^ 2 := by
      rw [show volume.restrict (Ioo a (a + 1)) = volume.restrict (Ioc a (a + 1)) from
        restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 1)]
      rfl
    rw [he]
    exact ⟨hl, hr⟩
  constructor
  · have h := integral_mono (htr a) (hinner.const_mul 2) fun theta => (hpoint theta).1
    rw [integral_const_mul, henergy] at h
    exact h
  · have h := integral_mono (htr (a + 1)) (hinner.const_mul 2) fun theta => (hpoint theta).2
    rw [integral_const_mul, henergy] at h
    exact h

end WP.V5.Stage1.FermiCollar
