import Papers.WP.Proof.Geometry.ActualComplexCollarEnergy.ComplexGradientDensity

/-! Complex full-collar averaging on the actual surface. Real and imaginary
energies add exactly; no factor 2 is lost when passing to complex trial spans. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

def complexConjugatedFermiPullback (Γ : Subgroup SL(2, ℝ)) (u : ActualPDE.Surface Γ → ℂ)
    (A : SL(2, ℝ)) (ell : ℝ) (p : ℝ × ℝ) : ℂ :=
  u (OrbitSurface.projection Γ (A • fermiPoint p.1 (ell * p.2)))

def complexAngularAverage (u : ℝ × ℝ → ℂ) (r : ℝ) : ℂ :=
  ∫ theta in Icc (0 : ℝ) 1, u (r, theta)

theorem actual_complex_lift_projection (Γ : Subgroup SL(2, ℝ))
    (u : ActualPDE.Surface Γ → ℂ) (z : ℍ) :
    ActualPDE.zeroExtendedLift Γ u (z : ℂ) = u (OrbitSurface.projection Γ z) := by
  unfold ActualPDE.zeroExtendedLift
  have hz : 0 < (z : ℂ).im := z.im_pos
  rw [dite_eq_left hz]

theorem actual_complex_surface_continuous (Γ : Subgroup SL(2, ℝ))
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet) :
    Continuous u := by
  apply (OrbitSurface.continuous_iff Γ u).mpr
  have hc := hu.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
    (fun z => z.im_pos)
  exact hc.congr (fun z => actual_complex_lift_projection Γ u z)

theorem continuous_complexConjugatedFermiPullback (Γ : Subgroup SL(2, ℝ))
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (A : SL(2, ℝ)) (ell : ℝ) : Continuous (complexConjugatedFermiPullback Γ u A ell) := by
  exact (actual_complex_surface_continuous Γ u hu).comp
    ((OrbitSurface.continuous_projection Γ).comp ((Homeomorph.smul A).continuous.comp
      (fermiChart.symm.continuous.comp
        (continuous_fst.prodMk (continuous_const.mul continuous_snd)))))

theorem complexAngularAverage_re (f : ℝ × ℝ → ℂ) (hf : Continuous f) (r : ℝ) :
    (complexAngularAverage f r).re = angularAverage (fun p => (f p).re) r := by
  exact (integral_re ((hf.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc)).symm

theorem complexAngularAverage_im (f : ℝ × ℝ → ℂ) (hf : Continuous f) (r : ℝ) :
    (complexAngularAverage f r).im = angularAverage (fun p => (f p).im) r := by
  exact (integral_im ((hf.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc)).symm

private theorem collar_gradient_integrable
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℝ)
    (hu : ContDiffOn ℝ 1 (realComplexLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (A : SL(2, ℝ)) (ell R : ℝ) :
    IntegrableOn (surfaceGradientDensity Γ u hu)
      (OrbitSurface.projection Γ '' conjugatedFermiPeriodStrip A ell R)
      (OrbitSurface.area Γ) := by
  let q : ℝ × ℝ → OrbitSurface Γ :=
    fun p => OrbitSurface.projection Γ (A • fermiPoint p.1 (ell * p.2))
  have hq : Continuous q := (OrbitSurface.continuous_projection Γ).comp
    ((Homeomorph.smul A).continuous.comp (fermiChart.symm.continuous.comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd))))
  have hi : IntegrableOn (surfaceGradientDensity Γ u hu)
      (q '' (Icc (-R) R ×ˢ Icc (0 : ℝ) 1)) (OrbitSurface.area Γ) :=
    (continuous_surfaceGradientDensity Γ u hu).continuousOn.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).image hq)
  apply hi.mono_set
  rintro _ ⟨z, ⟨w, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
  exact ⟨p, ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1, hp.2.2.le⟩⟩, rfl⟩

/-- Complex C1 functions retain precisely the SAME physical conductance κ,
not 2κ or κ/2, and the genuine actual quotient area. -/
theorem actual_conjugated_period_strip_complex_energy_bound
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (A : SL(2, ℝ)) (ell R : ℝ) (hell : 0 < ell) (hR : 0 < R)
    (hinj : InjOn (OrbitSurface.projection Γ) (conjugatedFermiPeriodStrip A ell R)) :
    conductance ell R *
      ‖complexAngularAverage (complexConjugatedFermiPullback Γ u A ell) R -
        complexAngularAverage (complexConjugatedFermiPullback Γ u A ell) (-R)‖ ^ 2 ≤
      ∫ p in OrbitSurface.projection Γ '' conjugatedFermiPeriodStrip A ell R,
        complexSurfaceGradientDensity Γ u hu p ∂OrbitSurface.area Γ := by
  have hre := actual_complex_lift_re_contDiffOn Γ u hu
  have him := actual_complex_lift_im_contDiffOn Γ u hu
  have hr := actual_conjugated_period_strip_energy_bound Γ (fun x => (u x).re) hre
    A ell R hell hR hinj
  have hi := actual_conjugated_period_strip_energy_bound Γ (fun x => (u x).im) him
    A ell R hell hR hinj
  have hcont := continuous_complexConjugatedFermiPullback Γ u hu A ell
  change _ ≤ ∫ p in OrbitSurface.projection Γ '' conjugatedFermiPeriodStrip A ell R,
    surfaceGradientDensity Γ (fun x => (u x).re) hre p +
      surfaceGradientDensity Γ (fun x => (u x).im) him p ∂OrbitSurface.area Γ
  rw [integral_add (collar_gradient_integrable Γ _ hre A ell R)
    (collar_gradient_integrable Γ _ him A ell R)]
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    complexAngularAverage_re _ hcont R, complexAngularAverage_re _ hcont (-R),
    complexAngularAverage_im _ hcont R, complexAngularAverage_im _ hcont (-R)]
  have hre_fun : (fun p => (complexConjugatedFermiPullback Γ u A ell p).re) =
      conjugatedFermiPullback Γ (fun x => (u x).re) A ell := rfl
  have him_fun : (fun p => (complexConjugatedFermiPullback Γ u A ell p).im) =
      conjugatedFermiPullback Γ (fun x => (u x).im) A ell := rfl
  rw [hre_fun, him_fun]
  nlinarith

open Axial Axial.Classification Axial.CyclicCoordinates
open WP.External.ShortLoopStraighteningGeometry

/-- The original simple loop supplies the injectivity; all complex endpoint
averages and the entire original collar energy are kept. -/
theorem actual_simple_loop_complex_collar_energy_bound
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (gamma : Γ) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|)
    (R : ℝ) (hR : 0 < R) (hwidth : R ≤ Real.arsinh
      (1 / Real.sinh (translationLength (gamma : SL(2, ℝ)) / 2))) :
    let ell := translationLength (gamma : SL(2, ℝ))
    let A := conjugator gamma hgamma
    conductance ell R *
      ‖complexAngularAverage (complexConjugatedFermiPullback Γ u A ell) R -
        complexAngularAverage (complexConjugatedFermiPullback Γ u A ell) (-R)‖ ^ 2 ≤
      ∫ p in OrbitSurface.projection Γ '' conjugatedFermiPeriodStrip A ell R,
        complexSurfaceGradientDensity Γ u hu p ∂OrbitSurface.area Γ := by
  apply actual_conjugated_period_strip_complex_energy_bound Γ u hu _ _ R
    (translationLength_pos gamma hgamma) hR
  exact actual_simple_collar_period_strip_injective Γ f hf F hF gamma hend hgamma R hwidth

end WP.V5.Stage1.FermiCollar
