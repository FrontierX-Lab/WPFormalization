import Papers.WP.Proof.Geometry.ActualNativeOppositeEndpoints.ActualNativeCatalogRadii
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! The original radial resistance profile gives a genuinely complex-linear
full-collar interpolation with the exact physical conductance ell/I. These
are construction and energy facts, not a global surface trial-map assumption. -/

noncomputable section

open Set MeasureTheory

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

def complexHarmonicRadial (R : ℝ) (p q : ℂ) (r : ℝ) : ℂ :=
  p + (harmonicRadial R 0 1 r : ℂ) * (q - p)

def complexHarmonicCylinder (R : ℝ) (p q : ℂ) (x : Plane) : ℂ :=
  complexHarmonicRadial R p q x.1

theorem complexHarmonicRadial_left (R : ℝ) (p q : ℂ) :
    complexHarmonicRadial R p q (-R) = p := by
  simp [complexHarmonicRadial, harmonicRadial_left]

theorem complexHarmonicRadial_right (R : ℝ) (p q : ℂ) (hR : 0 < R) :
    complexHarmonicRadial R p q R = q := by
  rw [complexHarmonicRadial, harmonicRadial_right R 0 1 hR]
  simp

theorem contDiff_complexHarmonicRadial (R : ℝ) (p q : ℂ) :
    ContDiff ℝ 1 (complexHarmonicRadial R p q) := by
  have hprim : ContDiff ℝ 1 resistancePrimitive :=
    Real.contDiff_arctan.comp Real.contDiff_sinh
  have hr : ContDiff ℝ 1 (harmonicRadial R 0 1) :=
    contDiff_const.add (contDiff_const.mul (hprim.sub contDiff_const))
  exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp hr).mul contDiff_const)

theorem hasDerivAt_complexHarmonicRadial (R : ℝ) (p q : ℂ) (r : ℝ) :
    HasDerivAt (complexHarmonicRadial R p q)
      (((deriv (harmonicRadial R 0 1) r : ℝ) : ℂ) * (q - p)) r := by
  have h := ((hasDerivAt_harmonicRadial R 0 1 r).ofReal_comp.mul_const (q - p)).const_add p
  rw [← (hasDerivAt_harmonicRadial R 0 1 r).deriv] at h
  exact h

theorem complexHarmonicRadial_energy (ell R : ℝ) (p q : ℂ) (hR : 0 < R) :
    (∫ r in (-R)..R, ell * Real.cosh r * ‖deriv (complexHarmonicRadial R p q) r‖ ^ 2) =
      conductance ell R * ‖q - p‖ ^ 2 := by
  have hfun : (fun r => ell * Real.cosh r * ‖deriv (complexHarmonicRadial R p q) r‖ ^ 2) =
      fun r => (ell * Real.cosh r * (deriv (harmonicRadial R 0 1) r) ^ 2) * ‖q - p‖ ^ 2 := by
    funext r
    rw [(hasDerivAt_complexHarmonicRadial R p q r).deriv]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hfun, intervalIntegral.integral_mul_const]
  change radialEnergy ell R (deriv (harmonicRadial R 0 1)) * ‖q - p‖ ^ 2 = _
  rw [harmonicRadial_energy ell R 0 1 hR]
  norm_num

theorem complexHarmonicCylinder_C1 (R : ℝ) (p q : ℂ) :
    ContDiff ℝ 1 (complexHarmonicCylinder R p q) :=
  (contDiff_complexHarmonicRadial R p q).comp contDiff_fst

theorem complexHarmonicCylinder_periodic (R : ℝ) (p q : ℂ) :
    cylinderPeriodic (complexHarmonicCylinder R p q) := fun _ _ => rfl

theorem complexHarmonicCylinder_energy (ell R : ℝ) (p q : ℂ) (hR : 0 < R) :
    physicalCylinderEnergy ell (-R) R (complexHarmonicCylinder R p q) =
      conductance ell R * ‖q - p‖ ^ 2 := by
  unfold physicalCylinderEnergy complexHarmonicCylinder
  simp only [deriv_const, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  exact complexHarmonicRadial_energy ell R p q hR

def complexHarmonicTrialMap (R : ℝ) : (ℂ × ℂ) →ₗ[ℂ] (Plane → ℂ) where
  toFun a := complexHarmonicCylinder R a.1 a.2
  map_add' a b := by
    funext x
    simp only [complexHarmonicCylinder, complexHarmonicRadial, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    ring
  map_smul' a b := by
    funext x
    simp only [complexHarmonicCylinder, complexHarmonicRadial, Prod.smul_fst, Prod.smul_snd,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

end WP.V5.Stage1.FermiCollar
