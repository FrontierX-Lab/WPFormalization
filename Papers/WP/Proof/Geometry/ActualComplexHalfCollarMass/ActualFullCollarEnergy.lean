import Papers.WP.Proof.Geometry.ActualComplexHalfCollarMass.ActualFullCollarMass
import Papers.WP.Proof.Geometry.ActualFermiWeakPullback.ActualFramedFermiWeakEnergy
import Papers.WP.Proof.Geometry.ActualFiniteNeckDirichlet.ClosedGraphNeckEnergy

/-! Exact full complex energy transport through the original physical Fermi
and SL charts. These are identities for the same original differential and
quotient area, with no comparison or spectral gap premise. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

theorem actual_conjugated_period_strip_integral
    (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (u : ActualPDE.Surface Gamma → ℝ) (hu : Continuous u)
    (A : SL(2, ℝ)) (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hinj : InjOn (OrbitSurface.projection Gamma) (conjugatedFermiPeriodStrip A ell R)) :
    (∫ z in OrbitSurface.projection Gamma '' conjugatedFermiPeriodStrip A ell R,
      u z ∂OrbitSurface.area Gamma) =
      ∫ r in (-R)..R, ell * Real.cosh r *
        (∫ theta in (0 : ℝ)..1,
          conjugatedFermiPullback Gamma u A ell (r, theta)) := by
  let v := conjugatedFermiPullback Gamma u A ell
  let F : ℍ → ℝ := fun z => u (OrbitSurface.projection Gamma (A • z))
  have he : MeasurableEmbedding (fun z : ℍ => A • z) :=
    (Homeomorph.smul A).measurableEmbedding
  have hs : MeasurableSet (conjugatedFermiPeriodStrip A ell R) :=
    he.measurableSet_image.mpr (measurableSet_fermiPeriodStrip ell R hell)
  have hm := OrbitSurface.measurePreserving_projection_area_restrict Gamma hs hinj
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hu.aestronglyMeasurable]
  have hmp : MeasurePreserving (fun z : ℍ => A • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ A) volume
  rw [conjugatedFermiPeriodStrip, hmp.setIntegral_image_emb he]
  change (∫ z in fermiPeriodStrip ell R, F z) = _
  let e := physicalFermiHomeomorph ell (ne_of_gt hell)
  have hc := (physicalFermiHomeomorph_measurePreserving ell hell).setIntegral_image_emb
    e.measurableEmbedding F (Ioo (-R) R ×ˢ Ico (0 : ℝ) 1)
  change (∫ z in fermiPeriodStrip ell R, F z) = _ at hc
  rw [hc]
  have hmeas : Measurable (fun p : Plane => ENNReal.ofReal (ell * Real.cosh p.1)) := by
    fun_prop
  rw [physicalFermiArea, setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _
      (measurableSet_Ioo.prod measurableSet_Ico)]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg hell.le (Real.cosh_pos _).le)]
  change (∫ p in Ioo (-R) R ×ˢ Ico (0 : ℝ) 1,
    ell * Real.cosh p.1 * v p) = _
  have hv : Continuous v := hu.comp ((OrbitSurface.continuous_projection Gamma).comp
    ((Homeomorph.smul A).continuous.comp (e.continuous)))
  have hw : Continuous (fun p : Plane => ell * Real.cosh p.1 * v p) := by
    fun_prop
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    restrict_Ioo_eq_restrict_Icc, restrict_Ico_eq_restrict_Icc]
  rw [Measure.prod_restrict]
  have hi : IntegrableOn (fun p : Plane => ell * Real.cosh p.1 * v p)
      (Icc (-R) R ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) :=
    hw.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [setIntegral_prod _ hi]
  simp_rw [integral_const_mul, integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (neg_le_self hR)]
  simp only [← intervalIntegral.integral_of_le zero_le_one]
  rfl


theorem actual_C1_framed_cotangent_density
    (Gamma : Subgroup SL(2, ℝ))
    (u : ActualPDE.Surface Gamma → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Gamma u) UpperHalfPlane.upperHalfPlaneSet)
    (A : SL(2, ℝ)) (ell : ℝ) (hell : ell ≠ 0) (p : Plane) :
    let v := complexConjugatedFermiPullback Gamma u A ell
    ell * Real.cosh p.1 * ‖fderiv ℝ v p (1, 0)‖ ^ 2 +
      (ell * Real.cosh p.1)⁻¹ * ‖fderiv ℝ v p (0, 1)‖ ^ 2 =
      ell * Real.cosh p.1 * complexSurfaceGradientDensity Gamma u hu
        (OrbitSurface.projection Gamma (A • fermiPoint p.1 (ell * p.2))) := by
  dsimp only
  let z := fermiPoint p.1 (ell * p.2)
  let f := planeLift Gamma u
  let L := fderiv ℝ f ((A • z).re, (A • z).im)
  let M := L.comp (fderiv ℝ (moebiusPlane A) (z.re, z.im))
  have hC : ContDiffOn ℝ 1 f upperPlane := by
    exact hu.comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn (fun _ hp => hp)
  have hf : DifferentiableAt ℝ f ((A • z).re, (A • z).im) :=
    (hC.differentiableOn (by norm_num)).differentiableAt
      ((isOpen_lt continuous_const continuous_snd).mem_nhds (A • z).im_pos)
  have hF : HasFDerivAt f L (moebiusPlane A (z.re, z.im)) := by
    rw [moebiusPlane_actual]
    exact hf.hasFDerivAt
  have hm : HasFDerivAt (f ∘ moebiusPlane A) M (z.re, z.im) := by
    convert hF.comp (z.re, z.im) (hasFDerivAt_moebiusPlane A z) using 1
    rw [← (hasFDerivAt_moebiusPlane A z).fderiv]
  have hfder : HasFDerivAt ((f ∘ moebiusPlane A) ∘ fermiPlane ell)
      (M.comp (fderiv ℝ (fermiPlane ell) p)) p := by
    convert hm.comp p (hasFDerivAt_fermiPlane ell p) using 1
    rw [← (hasFDerivAt_fermiPlane ell p).fderiv]
  have hfun : ((f ∘ moebiusPlane A) ∘ fermiPlane ell) =
      complexConjugatedFermiPullback Gamma u A ell := by
    funext q
    change planeLift Gamma u (moebiusPlane A
      ((fermiPoint q.1 (ell * q.2)).re, (fermiPoint q.1 (ell * q.2)).im)) = _
    rw [moebiusPlane_actual]
    exact actual_complex_lift_projection Gamma u (A • fermiPoint q.1 (ell * q.2))
  rw [hfun] at hfder
  have hr : fderiv ℝ (fermiPlane ell) p (1, 0) = fermiRadialVector ell p := by
    rw [(hasFDerivAt_fermiPlane ell p).fderiv]
    ext <;> simp [fermiPlaneFDeriv, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have ht : fderiv ℝ (fermiPlane ell) p (0, 1) = fermiAngularVector ell p := by
    rw [(hasFDerivAt_fermiPlane ell p).fderiv]
    ext <;> simp [fermiPlaneFDeriv, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  rw [hfder.fderiv]
  simp only [ContinuousLinearMap.comp_apply, hr, ht]
  rw [actual_complex_fermi_cotangent_energy M ell hell p,
    actual_complex_density_projection_eq_plane Gamma u hu]
  have hmob := actual_moebius_cotangent_energy A L z
  change z.im ^ 2 * (‖M (1, 0)‖ ^ 2 + ‖M (0, 1)‖ ^ 2) =
    (A • z).im ^ 2 * (‖L (1, 0)‖ ^ 2 + ‖L (0, 1)‖ ^ 2) at hmob
  have hj : physicalFermiJacobian ell p = ell * Real.cosh p.1 * z.im ^ 2 :=
    (div_eq_iff (pow_ne_zero 2 z.im_ne_zero)).mp (physicalFermiJacobian_area_density ell p)
  rw [hj, mul_assoc, hmob]


theorem actual_full_collar_physical_energy_eq
    (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (u : ActualPDE.Surface Gamma → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Gamma u) UpperHalfPlane.upperHalfPlaneSet)
    (A : SL(2, ℝ)) (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hinj : InjOn (OrbitSurface.projection Gamma) (conjugatedFermiPeriodStrip A ell R)) :
    physicalCylinderEnergy ell (-R) R (complexConjugatedFermiPullback Gamma u A ell) =
      ∫ z in OrbitSurface.projection Gamma '' conjugatedFermiPeriodStrip A ell R,
        complexSurfaceGradientDensity Gamma u hu z ∂OrbitSurface.area Gamma := by
  rw [actual_conjugated_period_strip_integral Gamma _
    (continuous_complexSurfaceGradientDensity Gamma u hu) A ell R hell hR hinj]
  unfold physicalCylinderEnergy
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro theta _
  dsimp only
  have hv := contDiff_complexConjugatedFermiPullback Gamma u hu A ell
  rw [original_radial_slice_deriv _ hv, original_angular_slice_deriv _ hv]
  exact actual_C1_framed_cotangent_density Gamma u hu A ell hell.ne' (r, theta)

theorem physicalCylinderEnergy_eq_coordinate_sums
    (ell lo hi : ℝ) (hell : 0 < ell) (v : Plane → ℂ) (hv : ContDiff ℝ 1 v) :
    physicalCylinderEnergy ell lo hi v =
      (∫ r in lo..hi, ell * Real.cosh r *
        (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (1, 0)‖ ^ 2)) +
      ∫ r in lo..hi, (ell * Real.cosh r)⁻¹ *
        (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (0, 1)‖ ^ 2) := by
  have hw : Continuous (fun r => ell * Real.cosh r) := continuous_const.mul Real.continuous_cosh
  have hwi : Continuous (fun r => (ell * Real.cosh r)⁻¹) :=
    hw.inv₀ fun r => (mul_pos hell (Real.cosh_pos r)).ne'
  have hdx : Continuous (fun p : Plane => ‖fderiv ℝ v p (1, 0)‖ ^ 2) :=
    ((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow 2
  have hdy : Continuous (fun p : Plane => ‖fderiv ℝ v p (0, 1)‖ ^ 2) :=
    ((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow 2
  have hr : IntervalIntegrable (fun r => ell * Real.cosh r *
      (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (1, 0)‖ ^ 2)) volume lo hi :=
    (hw.mul (continuous_circle_interval_integral _ hdx)).intervalIntegrable lo hi
  have ht : IntervalIntegrable (fun r => (ell * Real.cosh r)⁻¹ *
      (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (0, 1)‖ ^ 2)) volume lo hi :=
    (hwi.mul (continuous_circle_interval_integral _ hdy)).intervalIntegrable lo hi
  rw [← intervalIntegral.integral_add hr ht]
  unfold physicalCylinderEnergy
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  simp_rw [original_radial_slice_deriv v hv, original_angular_slice_deriv v hv]
  have hrTheta : IntervalIntegrable (fun theta => ell * Real.cosh r *
      ‖fderiv ℝ v (r, theta) (1, 0)‖ ^ 2) volume 0 1 :=
    ((hdx.comp (continuous_const.prodMk continuous_id)).const_mul _).intervalIntegrable 0 1
  have htTheta : IntervalIntegrable (fun theta => (ell * Real.cosh r)⁻¹ *
      ‖fderiv ℝ v (r, theta) (0, 1)‖ ^ 2) volume 0 1 :=
    ((hdy.comp (continuous_const.prodMk continuous_id)).const_mul _).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hrTheta htTheta,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

end WP.V5.Stage1.FermiCollar
