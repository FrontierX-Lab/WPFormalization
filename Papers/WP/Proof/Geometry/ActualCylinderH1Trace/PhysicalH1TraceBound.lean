import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.CylinderH1TraceBound

/-! The physical trace coefficient is the original circumference ell*cosh R.
Both boundary traces refer to the SAME weak function and actual derivatives;
the full physical energy, with period one and coefficient one, is retained. -/

noncomputable section

open MeasureTheory Set Filter

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem cylinder_physical_L2_integrable (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (f : Plane → ℂ) (hf : MemLp f 2 (cylinderMeasure R (R + 1))) :
    Integrable (fun p : Plane => ell * Real.cosh p.1 * ‖f p‖ ^ 2)
      (cylinderMeasure R (R + 1)) := by
  apply ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).bdd_mul
    (f := fun p : Plane => ell * Real.cosh p.1) (c := ell * Real.cosh (R + 1))
    ((continuous_const.mul (Real.continuous_cosh.comp continuous_fst)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos hell (Real.cosh_pos p.1))]
  apply mul_le_mul_of_nonneg_left _ hell.le
  apply Real.cosh_le_cosh.mpr
  rw [abs_of_nonneg (hR.trans hp.1.1.le), abs_of_nonneg (by linarith : 0 ≤ R + 1)]
  exact hp.1.2.le

theorem cylinder_H1_physical_energy_integrable (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (gx gy : Plane → ℂ) (hx : MemLp gx 2 (cylinderMeasure R (R + 1)))
    (hy : MemLp gy 2 (cylinderMeasure R (R + 1))) :
    Integrable (cylinderWeakPhysicalDensity ell gx gy) (cylinderMeasure R (R + 1)) := by
  have hrad := cylinder_physical_L2_integrable ell R hell hR gx hx
  have hinv : Integrable (fun p : Plane => (ell * Real.cosh p.1)⁻¹ * ‖gy p‖ ^ 2)
      (cylinderMeasure R (R + 1)) := by
    apply ((memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).mp hy).bdd_mul
      (f := fun p : Plane => (ell * Real.cosh p.1)⁻¹) (c := ell⁻¹)
      (((continuous_const.mul (Real.continuous_cosh.comp continuous_fst)).inv₀
        (fun p => (mul_pos hell (Real.cosh_pos p.1)).ne')).aestronglyMeasurable)
    apply Eventually.of_forall
    intro p
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hell (Real.cosh_pos p.1)))]
    exact inv_anti₀ hell (by nlinarith [Real.one_le_cosh p.1])
  exact hrad.add hinv

theorem physical_cylinder_L2_lower (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (f : Plane → ℂ) (hf : MemLp f 2 (cylinderMeasure R (R + 1))) :
    (ell * Real.cosh R) * (∫ p, ‖f p‖ ^ 2 ∂cylinderMeasure R (R + 1)) ≤
      ∫ p, ell * Real.cosh p.1 * ‖f p‖ ^ 2 ∂cylinderMeasure R (R + 1) := by
  have hnorm := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  rw [← integral_const_mul]
  apply integral_mono_ae (hnorm.const_mul _) (cylinder_physical_L2_integrable ell R hell hR f hf)
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hell.le
  apply Real.cosh_le_cosh.mpr
  rw [abs_of_nonneg hR, abs_of_nonneg (hR.trans hp.1.1.le)]
  exact hp.1.1.le

theorem actual_H1_physical_unit_trace_bound (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (f gx gy : Plane → ℂ) (qL qR : ℝ → ℂ)
    (ht : hasCylinderH1Traces R (R + 1) f gx gy qL qR) :
    (ell * Real.cosh R) * (∫ theta, ‖qL theta‖ ^ 2 ∂circleMeasure) ≤
      2 * ((∫ p, ell * Real.cosh p.1 * ‖f p‖ ^ 2 ∂cylinderMeasure R (R + 1)) +
        ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂cylinderMeasure R (R + 1)) ∧
    (ell * Real.cosh R) * (∫ theta, ‖qR theta‖ ^ 2 ∂circleMeasure) ≤
      2 * ((∫ p, ell * Real.cosh p.1 * ‖f p‖ ^ 2 ∂cylinderMeasure R (R + 1)) +
        ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂cylinderMeasure R (R + 1)) := by
  obtain ⟨hL, hU⟩ := unit_cylinder_H1_boundary_bound R f gx gy qL qR ht
  have hf := ht.2.2.2.2.1
  have hx := ht.2.2.2.2.2.1
  have hy := ht.2.2.2.2.2.2.1
  have hmf := physical_cylinder_L2_lower ell R hell hR f hf
  have hmx := physical_cylinder_L2_lower ell R hell hR gx hx
  have hrad : (∫ p, ell * Real.cosh p.1 * ‖gx p‖ ^ 2 ∂cylinderMeasure R (R + 1)) ≤
      ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂cylinderMeasure R (R + 1) := by
    apply integral_mono (cylinder_physical_L2_integrable ell R hell hR gx hx)
      (cylinder_H1_physical_energy_integrable ell R hell hR gx gy hx hy)
    intro p
    exact le_add_of_nonneg_right (mul_nonneg
      (inv_nonneg.mpr (mul_nonneg hell.le (Real.cosh_pos p.1).le)) (sq_nonneg _))
  have hscale : 0 ≤ ell * Real.cosh R := (mul_pos hell (Real.cosh_pos R)).le
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hL hscale]
  · nlinarith [mul_le_mul_of_nonneg_left hU hscale]

theorem actual_periodic_H1_physical_traces (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (f gx gy : Plane → ℂ) (hw : WeakGradientOn (openCylinder R (R + 1)) f gx gy)
    (hp : cylinderPeriodic f) (hpx : cylinderPeriodic gx) (hpy : cylinderPeriodic gy)
    (hf : MemLp f 2 (cylinderMeasure R (R + 1)))
    (hx : MemLp gx 2 (cylinderMeasure R (R + 1)))
    (hy : MemLp gy 2 (cylinderMeasure R (R + 1))) :
    ∃ qL qR : ℝ → ℂ, hasCylinderH1Traces R (R + 1) f gx gy qL qR ∧
      (ell * Real.cosh R) * (∫ theta, ‖qL theta‖ ^ 2 ∂circleMeasure) ≤
        2 * ((∫ p, ell * Real.cosh p.1 * ‖f p‖ ^ 2 ∂cylinderMeasure R (R + 1)) +
          ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂cylinderMeasure R (R + 1)) := by
  obtain ⟨qL, qR, ht⟩ := ApprovedClassical.cylinder_h1_density R (R + 1) (by linarith)
    f gx gy hw hp hpx hpy hf hx hy
  exact ⟨qL, qR, ht, (actual_H1_physical_unit_trace_bound ell R hell hR f gx gy qL qR ht).1⟩

end WP.V5.Stage1.FermiCollar
