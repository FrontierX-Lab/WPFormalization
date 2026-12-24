import Papers.WP.Proof.Geometry.ActualFermiWeakTransport.PhysicalFermiWeakTransport
import Papers.WP.Proof.Geometry.ActualFermiWeakTransport.ActualHyperbolicWeakEnergy

/-! The original weak derivatives are pulled back through the true Fermi
map. The differential and physical energy are computed, not supplied fields.
No C1 assumption on the original function or its weak derivatives is used. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

def fermiPullbackWeakGradientX (ell : ℝ) (gx gy : Plane → ℂ) (p : Plane) : ℂ :=
  coordinateCotangent (gx (fermiPlane ell p)) (gy (fermiPlane ell p))
    (fderiv ℝ (fermiPlane ell) p (1, 0))

def fermiPullbackWeakGradientY (ell : ℝ) (gx gy : Plane → ℂ) (p : Plane) : ℂ :=
  coordinateCotangent (gx (fermiPlane ell p)) (gy (fermiPlane ell p))
    (fderiv ℝ (fermiPlane ell) p (0, 1))

theorem actual_fermi_weakGradient_pullback (ell lo hi : ℝ) (hell : ell ≠ 0)
    (u gx gy : Plane → ℂ)
    (hw : WeakGradientOn (physicalFermiStrip ell lo hi) u gx gy) :
    WeakGradientOn (openCylinder lo hi) (u ∘ fermiPlane ell)
      (fermiPullbackWeakGradientX ell gx gy) (fermiPullbackWeakGradientY ell gx gy) := by
  apply ApprovedClassical.weak_coordinate_change (physicalFermiStrip ell lo hi)
    (openCylinder lo hi) (isOpen_physicalFermiStrip ell lo hi)
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const))
      (physicalFermiInverse ell) (fermiPlane ell)
      ((contDiffOn_physicalFermiInverse ell).mono inter_subset_left)
      (original_contDiff_fermiPlane ell).contDiffOn
      (physicalFermiInverse_maps_strip ell lo hi) (fermiPlane_maps_strip ell lo hi hell)
      (fun p hp => fermiPlane_physicalFermiInverse ell hell p hp.1)
      (fun p _ => physicalFermiInverse_fermiPlane ell hell p) u gx gy hw

theorem actual_fermi_pullback_cotangent_energy (ell : ℝ) (hell : ell ≠ 0)
    (gx gy : Plane → ℂ) (p : Plane) :
    cylinderWeakPhysicalDensity ell (fermiPullbackWeakGradientX ell gx gy)
      (fermiPullbackWeakGradientY ell gx gy) p =
        physicalFermiJacobian ell p *
          (‖gx (fermiPlane ell p)‖ ^ 2 + ‖gy (fermiPlane ell p)‖ ^ 2) := by
  have hr : fderiv ℝ (fermiPlane ell) p (1, 0) = fermiRadialVector ell p := by
    rw [(hasFDerivAt_fermiPlane ell p).fderiv]
    ext <;> simp [fermiPlaneFDeriv, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have ht : fderiv ℝ (fermiPlane ell) p (0, 1) = fermiAngularVector ell p := by
    rw [(hasFDerivAt_fermiPlane ell p).fderiv]
    ext <;> simp [fermiPlaneFDeriv, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have h := actual_complex_fermi_cotangent_energy
    (coordinateCotangent (gx (fermiPlane ell p)) (gy (fermiPlane ell p))) ell hell p
  simpa only [cylinderWeakPhysicalDensity, fermiPullbackWeakGradientX,
    fermiPullbackWeakGradientY, hr, ht, coordinateCotangent_apply,
    one_smul, zero_smul, add_zero, zero_add] using h

theorem actual_fermi_pullback_weak_energy (ell lo hi : ℝ) (hell : 0 < ell)
    (gx gy : Plane → ℂ) :
    actualWeakFermiEnergy ell lo hi gx gy =
      ∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell
        (fermiPullbackWeakGradientX ell gx gy) (fermiPullbackWeakGradientY ell gx gy) p)
          ∂modeCellMeasure lo hi := by
  unfold actualWeakFermiEnergy actualFermiCell
  rw [← actual_setLIntegral_fermi ell hell]
  unfold physicalFermiArea cylinderCell modeCellMeasure
  rw [restrict_withDensity (measurableSet_Ioo.prod measurableSet_Icc),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (by fun_prop) (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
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
    (‖gx (fermiPlane ell p)‖ ^ 2 + ‖gy (fermiPlane ell p)‖ ^ 2)) = _
  rw [actual_fermi_pullback_cotangent_energy ell hell.ne', hj]
  ring

end WP.V5.Stage1.FermiCollar
