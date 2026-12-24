import Papers.WP.Proof.Analysis.Cohomology.SmoothForms
import Papers.WP.Proof.Analysis.Cohomology.DiskRectangleStokes
import Papers.WP.Proof.Analysis.Cohomology.DiskPolarIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.CircleIntegral

noncomputable section
namespace WP.Geometry.DiskStokes
open SmoothForms MeasureTheory
open scoped ContDiff

def polarMap (p : Plane) : ℂ := Complex.polarCoord.symm p

theorem polarMap_smooth : ContDiff ℝ ∞ polarMap := by
  unfold polarMap
  simp only [Complex.polarCoord_symm_apply]
  have ho : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  exact (ho.comp contDiff_fst).mul
    ((ho.comp (Real.contDiff_cos.comp contDiff_snd)).add
      ((ho.comp (Real.contDiff_sin.comp contDiff_snd)).mul contDiff_const))

def polarDifferential (p : Plane) : Plane →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (fderivPolarCoordSymm p)

theorem polarMap_hasFDerivAt (p : Plane) :
    HasFDerivAt polarMap (polarDifferential p) p := by
  exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp p (hasFDerivAt_polarCoord_symm p)

@[simp] theorem polarMap_fderiv (p : Plane) :
    fderiv ℝ polarMap p = polarDifferential p := (polarMap_hasFDerivAt p).fderiv

@[simp] theorem polarDifferential_radial (p : Plane) :
    polarDifferential p (1,0) = Real.cos p.2 + Real.sin p.2 * Complex.I := by
  simp [polarDifferential, fderivPolarCoordSymm, Matrix.toLin_finTwoProd_toContinuousLinearMap,
    Complex.equivRealProdCLM_symm_apply]

@[simp] theorem polarDifferential_angular (p : Plane) :
    polarDifferential p (0,1) = -(p.1 * Real.sin p.2 : ℝ) + (p.1 * Real.cos p.2 : ℝ) * Complex.I := by
  simp [polarDifferential, fderivPolarCoordSymm, Matrix.toLin_finTwoProd_toContinuousLinearMap,
    Complex.equivRealProdCLM_symm_apply]

def polarPullback (a : smoothForms ℂ ℂ 1) (p : Plane) : Plane [⋀^Fin 1]→L[ℝ] ℂ :=
  (a.val (polarMap p)).compContinuousLinearMap (fderiv ℝ polarMap p)

theorem polarPullback_differentiable (a : smoothForms ℂ ℂ 1) :
    Differentiable ℝ (polarPullback a) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ polarMap) := polarMap_smooth.fderiv_right (by simp)
  intro p
  exact (((smooth ℂ ℂ a).differentiable (by simp)).comp
    (polarMap_smooth.differentiable (by simp)) p).continuousAlternatingMapCompContinuousLinearMap
      (hd.differentiable (by simp) p)

theorem polarPullback_extDeriv (a : smoothForms ℂ ℂ 1) (p : Plane) :
    extDeriv (polarPullback a) p =
      (extDeriv a.val (polarMap p)).compContinuousLinearMap (polarDifferential p) := by
  exact (extDeriv_pullback
    (((smooth ℂ ℂ a).differentiable (by simp)) (polarMap p))
    polarMap_smooth.contDiffAt (by simp)).trans (by rw [polarMap_fderiv])

@[simp] theorem polarMap_circle (r t : ℝ) : polarMap (r,t) = circleMap 0 r t := by
  simp [polarMap, Complex.polarCoord_symm_apply, circleMap, Complex.exp_ofReal_mul_I]

theorem polarDifferential_angular_circle (r t : ℝ) :
    polarDifferential (r,t) (0,1) = deriv (circleMap 0 r) t := by
  rw [polarDifferential_angular, deriv_circleMap]
  simp only [circleMap, zero_add, Complex.exp_ofReal_mul_I]
  apply Complex.ext <;> simp

def circleComponent (a : smoothForms ℂ ℂ 1) (R t : ℝ) : ℂ :=
  a.val (circleMap 0 R t) ![deriv (circleMap 0 R) t]

theorem polarPullback_angular (a : smoothForms ℂ ℂ 1) (r t : ℝ) :
    component (polarPullback a) (0,1) (r,t) = circleComponent a r t := by
  simp only [component, polarPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, polarMap_fderiv, polarMap_circle, polarDifferential_angular_circle,
    circleComponent]
  congr 1
  funext k
  fin_cases k
  rfl

theorem polarPullback_radial_endpoints (a : smoothForms ℂ ℂ 1) (r : ℝ) :
    component (polarPullback a) (1,0) (r,Real.pi) =
    component (polarPullback a) (1,0) (r,-Real.pi) := by
  simp [component, polarPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, polarMap, Complex.polarCoord_symm_apply]

@[simp] theorem polarPullback_angular_zero (a : smoothForms ℂ ℂ 1) (t : ℝ) :
    component (polarPullback a) (0,1) (0,t) = 0 := by
  simp only [component, polarPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, polarMap_fderiv, polarDifferential_angular]
  simp only [zero_mul, Complex.ofReal_zero, neg_zero, zero_add]
  exact (a.val (polarMap (0,t))).toAlternatingMap.map_coord_zero 0 rfl

theorem circleComponent_periodic (a : smoothForms ℂ ℂ 1) (R : ℝ) :
    Function.Periodic (circleComponent a R) (2 * Real.pi) := by
  intro t
  simp only [circleComponent, deriv_circleMap, periodic_circleMap 0 R t]

def areaCoefficient (a : smoothForms ℂ ℂ 1) (z : ℂ) : ℂ :=
  extDeriv a.val z ![1,Complex.I]

theorem areaCoefficient_continuous (a : smoothForms ℂ ℂ 1) : Continuous (areaCoefficient a) :=
  (ContinuousAlternatingMap.apply ℝ ℂ ℂ ![1,Complex.I]).continuous.comp
    (contDiff_extDeriv ℂ ℂ a).continuous

end WP.Geometry.DiskStokes
