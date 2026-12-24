import Papers.WP.Proof.Geometry.ActualComplexHalfCollarMass.PhysicalFullCollarMass
import Papers.WP.Proof.Geometry.ActualCyclicCollarH1.ActualSurfacePeriodicTrace

/-! The full physical mass is the original quotient-area integral on the
actual injective period strip. The endpoints and the whole angular spectrum
are unchanged under this genuine measure transport. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

theorem actual_conjugated_period_strip_square_mass
    (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (u : ActualPDE.Surface Gamma → ℂ) (hu : Continuous u)
    (A : SL(2, ℝ)) (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hinj : InjOn (OrbitSurface.projection Gamma) (conjugatedFermiPeriodStrip A ell R)) :
    (∫ z in OrbitSurface.projection Gamma '' conjugatedFermiPeriodStrip A ell R,
      ‖u z‖ ^ 2 ∂OrbitSurface.area Gamma) =
      ∫ r in (-R)..R, ell * Real.cosh r *
        (∫ theta in (0 : ℝ)..1,
          ‖complexConjugatedFermiPullback Gamma u A ell (r, theta)‖ ^ 2) := by
  let v := complexConjugatedFermiPullback Gamma u A ell
  let F : ℍ → ℝ := fun z => ‖u (OrbitSurface.projection Gamma (A • z))‖ ^ 2
  have he : MeasurableEmbedding (fun z : ℍ => A • z) :=
    (Homeomorph.smul A).measurableEmbedding
  have hs : MeasurableSet (conjugatedFermiPeriodStrip A ell R) :=
    he.measurableSet_image.mpr (measurableSet_fermiPeriodStrip ell R hell)
  have hm := OrbitSurface.measurePreserving_projection_area_restrict Gamma hs hinj
  have huc : Continuous (fun z => ‖u z‖ ^ 2) := hu.norm.pow 2
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable huc.aestronglyMeasurable]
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
    ell * Real.cosh p.1 * ‖v p‖ ^ 2) = _
  have hv : Continuous v := hu.comp ((OrbitSurface.continuous_projection Gamma).comp
    ((Homeomorph.smul A).continuous.comp (e.continuous)))
  have hw : Continuous (fun p : Plane => ell * Real.cosh p.1 * ‖v p‖ ^ 2) := by
    fun_prop
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    restrict_Ioo_eq_restrict_Icc, restrict_Ico_eq_restrict_Icc]
  rw [Measure.prod_restrict]
  have hi : IntegrableOn (fun p : Plane => ell * Real.cosh p.1 * ‖v p‖ ^ 2)
      (Icc (-R) R ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) :=
    hw.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [setIntegral_prod _ hi]
  simp_rw [integral_const_mul, integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (neg_le_self hR)]
  simp only [← intervalIntegral.integral_of_le zero_le_one]
  rfl

theorem actual_full_collar_C1_mass_bound
    (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (u : ActualPDE.Surface Gamma → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Gamma u) UpperHalfPlane.upperHalfPlaneSet)
    (A : SL(2, ℝ)) (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hperiod : ∀ r : ℝ, complexConjugatedFermiPullback Gamma u A ell (r, 1) =
      complexConjugatedFermiPullback Gamma u A ell (r, 0))
    (hinj : InjOn (OrbitSurface.projection Gamma) (conjugatedFermiPeriodStrip A ell R)) :
    let v := complexConjugatedFermiPullback Gamma u A ell
    (∫ z in OrbitSurface.projection Gamma '' conjugatedFermiPeriodStrip A ell R,
      ‖u z‖ ^ 2 ∂OrbitSurface.area Gamma) ≤
      2 * ell * Real.sinh R *
        (‖actualRadialCoefficient v 0 R‖ ^ 2 + ‖actualRadialCoefficient v 0 (-R)‖ ^ 2) +
        8 * (∫ r in (-R)..R, ell * Real.cosh r *
          (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (1, 0)‖ ^ 2)) +
        ((ell * Real.cosh R) ^ 2 / (2 * Real.pi) ^ 2) *
          ∫ r in (-R)..R, (ell * Real.cosh r)⁻¹ *
            (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (0, 1)‖ ^ 2) := by
  rw [actual_conjugated_period_strip_square_mass Gamma u
    (actual_complex_surface_continuous Gamma u hu) A ell R hell hR hinj]
  exact physical_full_C1_mass_bound ell R hell hR _
    (contDiff_complexConjugatedFermiPullback Gamma u hu A ell) hperiod

end WP.V5.Stage1.FermiCollar
