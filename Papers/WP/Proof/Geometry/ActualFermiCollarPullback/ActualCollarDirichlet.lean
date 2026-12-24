import Papers.WP.Proof.Geometry.ActualFermiCollarPullback.FermiAreaChange
import Papers.WP.Proof.Geometry.ActualFermiCollarPullback.ActualQuotientCollar

/-! The coordinate collar energy is the genuine hyperbolic Dirichlet integral
of the same lifted function on the actual H² strip. This is a C1 result, not a
postulated trace/gluing assertion for the full Neumann form domain. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

def hyperbolicGradientDensity (f : (ℝ × ℝ) → ℝ) (z : ℍ) : ℝ :=
  z.im ^ 2 * ((fderiv ℝ f (z.re, z.im) (1, 0)) ^ 2 +
    (fderiv ℝ f (z.re, z.im) (0, 1)) ^ 2)

def physicalCollarSet (ell R : ℝ) : Set ℍ :=
  (fun p => fermiPoint p.1 (ell * p.2)) '' (Icc (-R) R ×ˢ Icc (0 : ℝ) 1)

theorem actualFermiDirichletEnergy_eq_hyperbolic_integral
    (f : (ℝ × ℝ) → ℝ) (ell R : ℝ) (hell : 0 < ell) :
    actualFermiDirichletEnergy f ell R =
      ∫ z in physicalCollarSet ell R, hyperbolicGradientDensity f z := by
  let s : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (0 : ℝ) 1
  have hs : MeasurableSet s := measurableSet_Icc.prod measurableSet_Icc
  let e := physicalFermiHomeomorph ell (ne_of_gt hell)
  have hchange := (physicalFermiHomeomorph_measurePreserving ell hell).setIntegral_image_emb
    e.measurableEmbedding (hyperbolicGradientDensity f) s
  change (∫ z in physicalCollarSet ell R, hyperbolicGradientDensity f z) = _ at hchange
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (ell * Real.cosh p.1)) := by
    fun_prop
  rw [physicalFermiArea, setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _ hs] at hchange
  have hpoint (p : ℝ × ℝ) :
      (ENNReal.ofReal (ell * Real.cosh p.1)).toReal •
        hyperbolicGradientDensity f (e p) =
      physicalFermiJacobian ell p *
        ((fderiv ℝ f (fermiPlane ell p) (1, 0)) ^ 2 +
          (fderiv ℝ f (fermiPlane ell p) (0, 1)) ^ 2) := by
    rw [ENNReal.toReal_ofReal (mul_nonneg hell.le (Real.cosh_pos _).le)]
    change ell * Real.cosh p.1 *
      ((fermiPoint p.1 (ell * p.2)).im ^ 2 *
        ((fderiv ℝ f (fermiPlane ell p) (1, 0)) ^ 2 +
          (fderiv ℝ f (fermiPlane ell p) (0, 1)) ^ 2)) = _
    rw [← mul_assoc]
    have hweight := (div_eq_iff (pow_ne_zero 2
      (fermiPoint p.1 (ell * p.2)).im_ne_zero)).mp
      (physicalFermiJacobian_area_density ell p)
    rw [← hweight]
  change (∫ z in physicalCollarSet ell R, hyperbolicGradientDensity f z) =
    ∫ p in s, (ENNReal.ofReal (ell * Real.cosh p.1)).toReal •
      hyperbolicGradientDensity f (e p) at hchange
  simp_rw [hpoint] at hchange
  have hswap := (Measure.measurePreserving_swap
    (μ := volume.restrict (Icc (0 : ℝ) 1))
    (ν := volume.restrict (Icc (-R) R))).integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding
      (fun p : ℝ × ℝ => physicalFermiJacobian ell p *
        ((fderiv ℝ f (fermiPlane ell p) (1, 0)) ^ 2 +
          (fderiv ℝ f (fermiPlane ell p) (0, 1)) ^ 2))
  have hswap' : actualFermiDirichletEnergy f ell R =
      ∫ p in s, physicalFermiJacobian ell p *
        ((fderiv ℝ f (fermiPlane ell p) (1, 0)) ^ 2 +
          (fderiv ℝ f (fermiPlane ell p) (0, 1)) ^ 2) := by
    simpa only [actualFermiDirichletEnergy, rectangleMeasure, Measure.prod_restrict,
      Measure.volume_eq_prod, s, Prod.swap] using hswap
  exact hswap'.trans hchange.symm

/-- The C1 collar lower bound is now an integral against actual H² area. -/
theorem actual_hyperbolic_collar_energy_bound (f : (ℝ × ℝ) → ℝ)
    (hf : ContDiffOn ℝ 1 f {p | 0 < p.2})
    (ell R : ℝ) (hell : 0 < ell) (hR : 0 < R) :
    conductance ell R *
      (angularAverage (fun p => f (fermiPlane ell p)) R -
        angularAverage (fun p => f (fermiPlane ell p)) (-R)) ^ 2 ≤
      ∫ z in physicalCollarSet ell R, hyperbolicGradientDensity f z := by
  rw [← actualFermiDirichletEnergy_eq_hyperbolic_integral f ell R hell]
  exact actual_fermi_angular_average_energy_bound f hf ell R hell hR

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

/-- The same actual orbit-surface function, without a replacement collar model. -/
theorem actual_surface_lift_collar_energy_bound (Γ : Subgroup SL(2, ℝ))
    (u : ActualPDE.Surface Γ → ℝ)
    (hu : ContDiffOn ℝ 1 (quotientRealPlaneLift Γ u) {p | 0 < p.2})
    (ell R : ℝ) (hell : 0 < ell) (hR : 0 < R) :
    conductance ell R *
      (angularAverage (quotientFermiPullback Γ u ell) R -
        angularAverage (quotientFermiPullback Γ u ell) (-R)) ^ 2 ≤
      ∫ z in physicalCollarSet ell R, hyperbolicGradientDensity (quotientRealPlaneLift Γ u) z := by
  rw [← actualFermiDirichletEnergy_eq_hyperbolic_integral _ ell R hell]
  exact actual_quotient_collar_energy_bound Γ u hu ell R hell hR

end WP.V5.Stage1.FermiCollar
