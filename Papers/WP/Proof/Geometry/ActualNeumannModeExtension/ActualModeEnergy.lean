import Papers.WP.Proof.Geometry.ActualNeumannModeExtension.ConformalCollarModes
import Papers.WP.Proof.Geometry.ActualFermiCollarPullback.FermiPullbackEnergy

/-! The mode energy is realized by the actual differential on H². The
metric coefficients and period-one coordinate come from the genuine Fermi
chart, not an abstract cylinder supplied with a comparison assumption. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane

namespace WP.V5.Stage1.FermiCollar

def physicalCylinderEnergy (ell lo hi : ℝ) (v : ℝ × ℝ → ℂ) : ℝ :=
  ∫ r in lo..hi, ∫ theta in (0 : ℝ)..1,
    ell * Real.cosh r * ‖deriv (fun s => v (s, theta)) r‖ ^ 2 +
      (ell * Real.cosh r)⁻¹ * ‖deriv (fun t => v (r, t)) theta‖ ^ 2

theorem physicalCylinderMode_energy (ell lo hi : ℝ) (k : ℤ)
    (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) :
    physicalCylinderEnergy ell lo hi (cylinderMode k u) =
      physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) lo hi u := by
  unfold physicalCylinderEnergy physicalModeEnergy
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  have heq : (fun theta : ℝ => ell * Real.cosh r *
      ‖deriv (fun s => cylinderMode k u (s, theta)) r‖ ^ 2 +
      (ell * Real.cosh r)⁻¹ * ‖deriv (fun t => cylinderMode k u (r, t)) theta‖ ^ 2) =
      fun _ => (ell * Real.cosh r) * ‖deriv u r‖ ^ 2 +
        (ell * Real.cosh r)⁻¹ * (2 * Real.pi * |(k : ℝ)|) ^ 2 * ‖u r‖ ^ 2 := by
    funext theta
    rw [cylinderMode_radial_derivative k u hu, cylinderMode_angular_derivative]
    simp only [norm_mul, circleMode_norm, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, mul_pow, sq_abs]
    ring
  rw [heq, intervalIntegral.integral_const]
  simp

def actualModePlane (ell : ℝ) (k : ℤ) (u : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  u (Real.arsinh (p.1 / p.2)) *
    circleMode k ((Real.log p.2 +
      Real.log (Real.cosh (Real.arsinh (p.1 / p.2)))) / ell)

theorem actualModePlane_fermi (ell : ℝ) (hell : ell ≠ 0) (k : ℤ)
    (u : ℝ → ℂ) (p : ℝ × ℝ) :
    actualModePlane ell k u (fermiPlane ell p) = cylinderMode k u p := by
  have hcoord := fermiCoordinates_point p.1 (ell * p.2)
  have hs := congrArg Prod.snd hcoord
  change Real.log (fermiPoint p.1 (ell * p.2)).im +
    Real.log (Real.cosh (Real.arsinh
      ((fermiPoint p.1 (ell * p.2)).re / (fermiPoint p.1 (ell * p.2)).im))) =
        ell * p.2 at hs
  unfold actualModePlane fermiPlane
  dsimp only
  rw [hs, fermiPoint_slope, Real.arsinh_sinh, mul_div_cancel_left₀ _ hell]
  rfl

theorem actualModePlane_contDiffOn (ell : ℝ) (k : ℤ) (u : ℝ → ℂ)
    (hu : ContDiff ℝ 1 u) :
    ContDiffOn ℝ 1 (actualModePlane ell k u) {p | 0 < p.2} := by
  have hr : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => Real.arsinh (p.1 / p.2))
      {p | 0 < p.2} :=
    Real.contDiff_arsinh.comp_contDiffOn
      (contDiff_fst.contDiffOn.div contDiff_snd.contDiffOn (fun _ hp => ne_of_gt hp))
  have hs : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ => (Real.log p.2 + Real.log (Real.cosh (Real.arsinh (p.1 / p.2)))) / ell)
      {p | 0 < p.2} :=
    ((contDiff_snd.contDiffOn.log (fun _ hp => ne_of_gt hp)).add
      ((Real.contDiff_cosh.comp_contDiffOn hr).log
        (fun p _ => ne_of_gt (Real.cosh_pos _)))).div_const ell
  have he : ContDiff ℝ 1 (circleMode k) := by
    unfold circleMode
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  exact (hu.comp_contDiffOn hr).mul (he.comp_contDiffOn hs)

private theorem complex_clm_plane (L : (ℝ × ℝ) →L[ℝ] ℂ) (p : ℝ × ℝ) :
    L p = p.1 • L (1, 0) + p.2 • L (0, 1) := by
  have heq : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
  calc
    L p = L (p.1 • (1, 0) + p.2 • (0, 1)) := congrArg L heq
    _ = _ := by rw [map_add, map_smul, map_smul]

/-- Exact complex cotangent identity for the actual Fermi derivative vectors. -/
theorem actual_complex_fermi_cotangent_energy (L : (ℝ × ℝ) →L[ℝ] ℂ)
    (ell : ℝ) (hell : ell ≠ 0) (p : ℝ × ℝ) :
    ell * Real.cosh p.1 * ‖L (fermiRadialVector ell p)‖ ^ 2 +
      (ell * Real.cosh p.1)⁻¹ * ‖L (fermiAngularVector ell p)‖ ^ 2 =
    physicalFermiJacobian ell p * (‖L (1, 0)‖ ^ 2 + ‖L (0, 1)‖ ^ 2) := by
  rw [complex_clm_plane L (fermiRadialVector ell p),
    complex_clm_plane L (fermiAngularVector ell p), physicalFermiJacobian_eq]
  unfold fermiRadialVector fermiAngularVector fermiVelocity
  dsimp only
  simp only [one_mul, zero_mul, zero_add, add_zero, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have hc : Real.cosh p.1 ≠ 0 := ne_of_gt (Real.cosh_pos p.1)
  field_simp
  nlinarith [Real.cosh_sq_sub_sinh_sq p.1]

def actualModeJacobianEnergy (ell lo hi : ℝ) (f : ℝ × ℝ → ℂ) : ℝ :=
  ∫ r in lo..hi, ∫ theta in (0 : ℝ)..1, physicalFermiJacobian ell (r, theta) *
    (‖fderiv ℝ f (fermiPlane ell (r, theta)) (1, 0)‖ ^ 2 +
      ‖fderiv ℝ f (fermiPlane ell (r, theta)) (0, 1)‖ ^ 2)

/-- A genuine local H² Dirichlet integral in actual Fermi coordinates; the
Poincare y² gradient and y⁻² area density cancel exactly in the Jacobian. -/
theorem actualModeJacobianEnergy_eq_physical (ell lo hi : ℝ) (hell : ell ≠ 0)
    (f : ℝ × ℝ → ℂ) (hf : ContDiffOn ℝ 1 f {p | 0 < p.2}) :
    actualModeJacobianEnergy ell lo hi f =
      physicalCylinderEnergy ell lo hi (fun p => f (fermiPlane ell p)) := by
  unfold actualModeJacobianEnergy physicalCylinderEnergy
  apply intervalIntegral.integral_congr
  intro r _
  apply intervalIntegral.integral_congr
  intro theta _
  have hdiff : DifferentiableAt ℝ f (fermiPlane ell (r, theta)) :=
    (hf.differentiableOn (by norm_num)).differentiableAt
      ((isOpen_lt continuous_const continuous_snd).mem_nhds
        (fermiPoint r (ell * theta)).im_pos)
  have hr := hdiff.hasFDerivAt.comp_hasDerivAt r (fermiPlane_radial_derivative ell r theta)
  have ht := hdiff.hasFDerivAt.comp_hasDerivAt theta (fermiPlane_angular_derivative ell r theta)
  dsimp only [Function.comp_def] at hr ht
  dsimp only
  rw [hr.deriv, ht.deriv]
  exact (actual_complex_fermi_cotangent_energy (fderiv ℝ f (fermiPlane ell (r, theta)))
    ell hell (r, theta)).symm

theorem actualModeJacobianEnergy_eq_mode (ell lo hi : ℝ) (hell : ell ≠ 0)
    (k : ℤ) (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) :
    actualModeJacobianEnergy ell lo hi (actualModePlane ell k u) =
      physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) lo hi u := by
  rw [actualModeJacobianEnergy_eq_physical ell lo hi hell _
    (actualModePlane_contDiffOn ell k u hu)]
  have heq : (fun p => actualModePlane ell k u (fermiPlane ell p)) = cylinderMode k u :=
    funext (actualModePlane_fermi ell hell k u)
  rw [heq, physicalCylinderMode_energy ell lo hi k u hu]

/-- The actual H² differentials of the inward free-waist mode and the SAME
full matching trace satisfy the original factor-two outer-strip estimate. -/
theorem actual_physical_mode_extension_bound (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (k : ℤ) (hk : k ≠ 0) (c : ℂ) (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u)
    (htrace : u (outerStripConformalLength ell R) = c) :
    actualModeJacobianEnergy ell 0 R
      (actualModePlane ell k
        (complexFreeMode (2 * Real.pi * |(k : ℝ)|) (collarConformalCoordinate ell R) c ∘
          collarConformalCoordinate ell)) ≤
      2 * actualModeJacobianEnergy ell R (R + 1)
        (actualModePlane ell k (u ∘ outerConformalCoordinate ell R)) := by
  have hout : ContDiff ℝ 1 (outerConformalCoordinate ell R) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun r => (hasDerivAt_outerConformalCoordinate ell R r hell.ne').differentiableAt, ?_⟩
    have heq : deriv (outerConformalCoordinate ell R) = fun r => -(ell * Real.cosh r)⁻¹ :=
      funext fun r => (hasDerivAt_outerConformalCoordinate ell R r hell.ne').deriv
    rw [heq]
    exact (continuous_conformal_density ell hell.ne').neg
  rw [actualModeJacobianEnergy_eq_mode ell 0 R hell.ne' k _
      ((contDiff_complexFreeMode _ _ _).comp (contDiff_collarConformalCoordinate ell hell.ne')),
    actualModeJacobianEnergy_eq_mode ell R (R + 1) hell.ne' k _ (hu.comp hout)]
  exact physical_mode_extension_bound ell R hell hR hsmall k hk c u hu htrace

end WP.V5.Stage1.FermiCollar
