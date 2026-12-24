import Papers.WP.Proof.Geometry.ActualCenteredNativeTrace.CylinderH1Centering

/-! A period-one outer unit strip may lie on either radial side. The trace
coefficient is the SAME physical circumference ell*cosh R, with original
complex endpoint means centered by any given c. No trace bound is assumed. -/

noncomputable section

open Set MeasureTheory Filter

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem signed_cylinder_physical_mass_integrable (ell R a : ℝ) (hell : 0 < ell)
    (hupper : ∀ r ∈ Ioo a (a + 1), |r| ≤ R + 1)
    (f : Plane → ℂ) (hf : MemLp f 2 (cylinderMeasure a (a + 1))) :
    Integrable (fun p : Plane => ell * Real.cosh p.1 * ‖f p‖ ^ 2)
      (cylinderMeasure a (a + 1)) := by
  apply hf.norm.integrable_sq.bdd_mul
    (f := fun p : Plane => ell * Real.cosh p.1) (c := ell * Real.cosh (R + 1))
    ((continuous_const.mul (Real.continuous_cosh.comp continuous_fst)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos hell (Real.cosh_pos p.1))]
  apply mul_le_mul_of_nonneg_left _ hell.le
  exact Real.cosh_le_cosh.mpr ((hupper p.1 hp.1).trans (le_abs_self _))

theorem signed_cylinder_physical_energy_integrable (ell R a : ℝ) (hell : 0 < ell)
    (hupper : ∀ r ∈ Ioo a (a + 1), |r| ≤ R + 1) (gx gy : Plane → ℂ)
    (hx : MemLp gx 2 (cylinderMeasure a (a + 1)))
    (hy : MemLp gy 2 (cylinderMeasure a (a + 1))) :
    Integrable (cylinderWeakPhysicalDensity ell gx gy) (cylinderMeasure a (a + 1)) := by
  have hrad := signed_cylinder_physical_mass_integrable ell R a hell hupper gx hx
  have hinv : Integrable (fun p : Plane => (ell * Real.cosh p.1)⁻¹ * ‖gy p‖ ^ 2)
      (cylinderMeasure a (a + 1)) := by
    apply hy.norm.integrable_sq.bdd_mul
      (f := fun p : Plane => (ell * Real.cosh p.1)⁻¹) (c := ell⁻¹)
      (((continuous_const.mul (Real.continuous_cosh.comp continuous_fst)).inv₀
        (fun p => (mul_pos hell (Real.cosh_pos p.1)).ne')).aestronglyMeasurable)
    apply Eventually.of_forall
    intro p
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hell (Real.cosh_pos p.1)))]
    exact inv_anti₀ hell (by nlinarith [Real.one_le_cosh p.1])
  exact hrad.add hinv

theorem signed_cylinder_physical_mass_lower (ell R a : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hlower : ∀ r ∈ Ioo a (a + 1), R ≤ |r|)
    (hupper : ∀ r ∈ Ioo a (a + 1), |r| ≤ R + 1)
    (f : Plane → ℂ) (hf : MemLp f 2 (cylinderMeasure a (a + 1))) :
    (ell * Real.cosh R) * (∫ p, ‖f p‖ ^ 2 ∂cylinderMeasure a (a + 1)) ≤
      ∫ p, ell * Real.cosh p.1 * ‖f p‖ ^ 2 ∂cylinderMeasure a (a + 1) := by
  rw [← integral_const_mul]
  apply integral_mono_ae (hf.norm.integrable_sq.const_mul _)
    (signed_cylinder_physical_mass_integrable ell R a hell hupper f hf)
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hell.le
  apply Real.cosh_le_cosh.mpr
  simpa only [abs_of_nonneg hR] using hlower p.1 hp.1

theorem signed_H1_centered_endpoint_mean_bound (ell R a : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hlower : ∀ r ∈ Ioo a (a + 1), R ≤ |r|)
    (hupper : ∀ r ∈ Ioo a (a + 1), |r| ≤ R + 1)
    (f gx gy : Plane → ℂ) (qL qR : ℝ → ℂ)
    (ht : hasCylinderH1Traces a (a + 1) f gx gy qL qR) (c : ℂ) :
    let K := 2 * ((∫ p, ell * Real.cosh p.1 * ‖f p - c‖ ^ 2
      ∂cylinderMeasure a (a + 1)) +
        ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂cylinderMeasure a (a + 1))
    (ell * Real.cosh R) * ‖(∫ theta, qL theta ∂circleMeasure) - c‖ ^ 2 ≤ K ∧
    (ell * Real.cosh R) * ‖(∫ theta, qR theta ∂circleMeasure) - c‖ ^ 2 ≤ K := by
  let : IsFiniteMeasure circleMeasure := by unfold circleMeasure; infer_instance
  have htt := cylinder_H1_traces_sub_const a (a + 1) f gx gy qL qR ht c
  have hunit := unit_cylinder_H1_boundary_bound a (fun p => f p - c) gx gy
    (fun theta => qL theta - c) (fun theta => qR theta - c) htt
  have hf := htt.2.2.2.2.1
  have hx := htt.2.2.2.2.2.1
  have hy := htt.2.2.2.2.2.2.1
  have hmass := signed_cylinder_physical_mass_lower ell R a hell hR hlower hupper _ hf
  have hgrad := signed_cylinder_physical_mass_lower ell R a hell hR hlower hupper gx hx
  have hrad : (∫ p, ell * Real.cosh p.1 * ‖gx p‖ ^ 2 ∂cylinderMeasure a (a + 1)) ≤
      ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂cylinderMeasure a (a + 1) := by
    apply integral_mono
      (signed_cylinder_physical_mass_integrable ell R a hell hupper gx hx)
      (signed_cylinder_physical_energy_integrable ell R a hell hupper gx gy hx hy)
    intro p
    exact le_add_of_nonneg_right (mul_nonneg
      (inv_nonneg.mpr (mul_nonneg hell.le (Real.cosh_pos p.1).le)) (sq_nonneg _))
  have hscale : 0 ≤ ell * Real.cosh R := (mul_pos hell (Real.cosh_pos R)).le
  have hmean (q : ℝ → ℂ) (hq : MemLp q 2 circleMeasure) :
      ‖(∫ theta, q theta ∂circleMeasure) - c‖ ^ 2 ≤
        ∫ theta, ‖q theta - c‖ ^ 2 ∂circleMeasure := by
    have h := actual_circle_mean_square_le (fun theta => q theta - c)
      (hq.sub (continuous_circle_memLp _ continuous_const))
    have hconst : (∫ _theta : ℝ, c ∂circleMeasure) = c := by simp [circleMeasure]
    rwa [integral_sub (hq.integrable (by norm_num)) (integrable_const c), hconst] at h
  constructor
  · have hm := mul_le_mul_of_nonneg_left (hmean qL ht.2.2.2.2.2.2.2.1) hscale
    have hu := mul_le_mul_of_nonneg_left hunit.1 hscale
    nlinarith
  · have hm := mul_le_mul_of_nonneg_left (hmean qR ht.2.2.2.2.2.2.2.2.1) hscale
    have hu := mul_le_mul_of_nonneg_left hunit.2 hscale
    nlinarith

end WP.V5.Stage1.FermiCollar
