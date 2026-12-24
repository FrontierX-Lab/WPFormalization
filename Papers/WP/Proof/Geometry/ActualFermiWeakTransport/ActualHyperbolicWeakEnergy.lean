import Papers.WP.Proof.Geometry.ActualFermiWeakTransport.PhysicalFermiWeakTransport

/-! The weak energy and L2 mass use the ORIGINAL upper-half-plane volume on
an actual Fermi cell. Exact change of variables, including the Poincare y²,
relates them to the original physical cylinder. No abstract metric is added. -/

noncomputable section

open MeasureTheory Set Filter
open scoped UpperHalfPlane ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

def actualFermiCell (ell lo hi : ℝ) : Set ℍ :=
  (fun p : Plane => fermiPoint p.1 (ell * p.2)) '' cylinderCell lo hi

def actualWeakFermiEnergy (ell lo hi : ℝ) (gx gy : Plane → ℂ) : ℝ≥0∞ :=
  ∫⁻ z in actualFermiCell ell lo hi,
    ENNReal.ofReal (z.im ^ 2 * (‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2))

def actualFermiL2Mass (ell lo hi : ℝ) (u : Plane → ℂ) : ℝ≥0∞ :=
  ∫⁻ z in actualFermiCell ell lo hi, ENNReal.ofReal (‖u (z.re, z.im)‖ ^ 2)

theorem actual_weakFermiEnergy_eq_physical (ell lo hi : ℝ) (hell : 0 < ell)
    (gx gy : Plane → ℂ) :
    actualWeakFermiEnergy ell lo hi (fermiWeakGradientX ell gx gy) (fermiWeakGradientY ell gx gy) =
      ∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell gx gy p) ∂modeCellMeasure lo hi := by
  unfold actualWeakFermiEnergy actualFermiCell
  rw [← actual_setLIntegral_fermi ell hell]
  unfold physicalFermiArea cylinderCell modeCellMeasure
  rw [restrict_withDensity (measurableSet_Ioo.prod measurableSet_Icc),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (by fun_prop) (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply lintegral_congr_ae
  filter_upwards with p
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (mul_nonneg hell.le (Real.cosh_pos p.1).le)]
  apply congrArg ENNReal.ofReal
  have hj : physicalFermiJacobian ell p =
      ell * Real.cosh p.1 * (fermiPoint p.1 (ell * p.2)).im ^ 2 :=
    (div_eq_iff (pow_ne_zero 2 (fermiPoint p.1 (ell * p.2)).im_ne_zero)).mp
      (physicalFermiJacobian_area_density ell p)
  change ell * Real.cosh p.1 * ((fermiPoint p.1 (ell * p.2)).im ^ 2 *
    (‖fermiWeakGradientX ell gx gy (fermiPlane ell p)‖ ^ 2 +
      ‖fermiWeakGradientY ell gx gy (fermiPlane ell p)‖ ^ 2)) = _
  rw [actual_inverse_weak_cotangent_energy ell hell.ne', hj]
  ring

theorem actual_fermiL2Mass_eq_physical (ell lo hi : ℝ) (hell : 0 < ell)
    (u : Plane → ℂ) :
    actualFermiL2Mass ell lo hi (u ∘ physicalFermiInverse ell) =
      ∫⁻ p, ENNReal.ofReal (ell * Real.cosh p.1) * ENNReal.ofReal (‖u p‖ ^ 2)
        ∂modeCellMeasure lo hi := by
  unfold actualFermiL2Mass actualFermiCell
  rw [← actual_setLIntegral_fermi ell hell]
  unfold physicalFermiArea cylinderCell modeCellMeasure
  rw [restrict_withDensity (measurableSet_Ioo.prod measurableSet_Icc),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (by fun_prop) (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply lintegral_congr_ae
  filter_upwards with p
  dsimp only [Pi.mul_apply, Function.comp_apply]
  rw [show ((fermiPoint p.1 (ell * p.2)).re,
    (fermiPoint p.1 (ell * p.2)).im) = fermiPlane ell p from rfl,
      physicalFermiInverse_fermiPlane ell hell.ne']

theorem actual_fermiL2Mass_finite (ell hi : ℝ) (hell : 0 < ell) (hhi : 0 ≤ hi)
    (u : Plane → ℂ) (hu : MemLp u 2 (modeCellMeasure 0 hi)) :
    actualFermiL2Mass ell 0 hi (u ∘ physicalFermiInverse ell) < ⊤ := by
  rw [actual_fermiL2Mass_eq_physical ell 0 hi hell]
  have hiu := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hfinite : (∫⁻ p, ENNReal.ofReal (‖u p‖ ^ 2) ∂modeCellMeasure 0 hi) < ⊤ := by
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun p => sq_nonneg ‖u p‖))).mp
      hiu.hasFiniteIntegral
  have hbound : (∫⁻ p, ENNReal.ofReal (ell * Real.cosh p.1) * ENNReal.ofReal (‖u p‖ ^ 2)
      ∂modeCellMeasure 0 hi) ≤
      ENNReal.ofReal (ell * Real.cosh hi) *
        ∫⁻ p, ENNReal.ofReal (‖u p‖ ^ 2) ∂modeCellMeasure 0 hi := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
    gcongr 1
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hell.le
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg hp.1.1.le, abs_of_nonneg hhi]
    exact hp.1.2.le
  exact lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite)

end WP.V5.Stage1.FermiCollar
