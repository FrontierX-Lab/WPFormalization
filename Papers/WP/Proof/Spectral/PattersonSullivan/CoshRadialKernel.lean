import Papers.WP.Proof.Spectral.PattersonSullivan.CoshCoordinates
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! A smooth positive hyperbolic radial kernel comparable to the literal
Poincaré summand, and its exact differential expression. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

open Filter Set InnerProductSpace ContinuousLinearMap
open scoped UpperHalfPlane Topology Laplacian

namespace WP.V5.Spectral.PattersonSullivan

def radialHessian (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (radialXX z • Complex.reCLM + radialXY z • Complex.imCLM).smulRight Complex.reCLM +
    (radialXY z • Complex.reCLM + radialYY z • Complex.imCLM).smulRight Complex.imCLM

theorem radialGradient_hasFDerivAt {z : ℂ} (hz : z.im ≠ 0) :
    HasFDerivAt radialGradient (radialHessian z) z := by
  have hx := (hasFDerivAt_radialX hz).smul_const Complex.reCLM
  have hy := (hasFDerivAt_radialY hz).smul_const Complex.imCLM
  exact hx.add hy

/-- The positive sign is the sign in ActualPDE. This identity uses the
literal Euclidean Laplacian and the original Poincaré height factor. -/
theorem positiveLaplacian_coshProfile {f f₁ f₂ : ℝ → ℝ}
    (h₀ : ∀ t, 0 < t → HasDerivAt f (f₁ t) t)
    (h₁ : ∀ t, 0 < t → HasDerivAt f₁ (f₂ t) t) {z : ℂ} (hz : 0 < z.im) :
    -z.im^2 * Δ (fun w => f (coshRadius w)) z =
      -(f₂ (coshRadius z) * (coshRadius z^2-1) + f₁ (coshRadius z) * (2*coshRadius z)) := by
  let H := coshRadius
  let U : ℂ → ℝ := f ∘ H
  have hD : fderiv ℝ U =ᶠ[𝓝 z] fun w => f₁ (H w) • radialGradient w := by
    have hNear : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im :=
      Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)
    filter_upwards [hNear] with w hw
    exact ((h₀ _ (coshRadius_pos hw)).comp_hasFDerivAt w (hasFDerivAt_coshRadius hw.ne')).fderiv
  have hF : HasFDerivAt (f₁ ∘ H) (f₂ (H z) • radialGradient z) z :=
    (h₁ _ (coshRadius_pos hz)).comp_hasFDerivAt z (hasFDerivAt_coshRadius hz.ne')
  have hG := radialGradient_hasFDerivAt hz.ne'
  have hSecond : fderiv ℝ (fderiv ℝ U) z = f₁ (H z) • radialHessian z +
      (f₂ (H z) • radialGradient z).smulRight (radialGradient z) :=
    hD.fderiv_eq.trans (hF.smul hG).fderiv
  have hL : Δ U z =
      f₂ (H z)*(radialX z^2+radialY z^2) + f₁ (H z)*(radialXX z+radialYY z) := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,hSecond]
    simp [radialGradient,radialHessian,smulRight_apply]
    ring
  change -z.im^2 * Δ U z = _
  rw [hL]
  calc
    _ = -(f₂ (H z)*(z.im^2 * (radialX z^2+radialY z^2)) +
      f₁ (H z)*(z.im^2 * (radialXX z+radialYY z))) := by ring
    _ = _ := by rw [radialGradient_squared hz.ne',radialHessian_trace hz.ne']

def coshPoincareKernel (s : ℝ) (z : ℂ) : ℝ := coshRadius z ^ (-s)

theorem coshPoincareKernel_pos (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    0 < coshPoincareKernel s z := Real.rpow_pos_of_pos (coshRadius_pos hz) _

theorem hasDerivAt_poincare_rpow (s : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun q : ℝ => q^(-s)) (-s*t^(-s-1)) t :=
  Real.hasDerivAt_rpow_const (Or.inl ht.ne')

theorem hasDerivAt_poincare_rpow_derivative (s : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun q : ℝ => -s*q^(-s-1)) (s*(s+1)*t^(-s-2)) t := by
  have h := (Real.hasDerivAt_rpow_const (p := -s-1) (Or.inl ht.ne')).const_mul (-s)
  convert h using 1
  rw [show -s-1-1 = -s-2 by ring]
  ring

theorem positiveLaplacian_coshPoincareKernel (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    -z.im^2 * Δ (coshPoincareKernel s) z =
      s*(1-s)*coshPoincareKernel s z + s*(s+1)*coshRadius z ^ (-s-2) := by
  let t := coshRadius z
  have ht : 0 < t := coshRadius_pos hz
  have hL := positiveLaplacian_coshProfile
    (fun _ => hasDerivAt_poincare_rpow s) (fun _ => hasDerivAt_poincare_rpow_derivative s) hz
  change -z.im^2 * Δ (coshPoincareKernel s) z =
    -(s*(s+1)*t^(-s-2)*(t^2-1) + (-s*t^(-s-1))*(2*t)) at hL
  rw [hL]
  have hA : t^(-s-1)*t = t^(-s) := by
    rw [Real.rpow_sub ht,Real.rpow_one,div_mul_cancel₀ _ ht.ne']
  have hB : t^(-s-2)*t^2 = t^(-s) := by
    rw [Real.rpow_sub ht,show (2:ℝ)=(↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast,div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')]
  change _ = s*(1-s)*t^(-s)+s*(s+1)*t^(-s-2)
  linear_combination (2*s)*hA - (s*(s+1))*hB

theorem coshPoincareKernel_comparison {s : ℝ} (hs : 0 ≤ s) (z : ℍ) :
    Real.exp (-s*dist UpperHalfPlane.I z) ≤ coshPoincareKernel s z ∧
      coshPoincareKernel s z ≤ (2:ℝ)^s * Real.exp (-s*dist UpperHalfPlane.I z) := by
  let d := dist UpperHalfPlane.I z
  have hd : 0 ≤ d := dist_nonneg
  have hExp : Real.exp (-s*d) = (Real.exp d)^(-s) := by rw [mul_comm,Real.exp_mul]
  have hc : Real.exp d/2 ≤ Real.cosh d ∧ Real.cosh d ≤ Real.exp d := by
    rw [Real.cosh_eq]
    have h₁ := Real.exp_pos (-d)
    have h₂ : Real.exp (-d) ≤ Real.exp d := Real.exp_le_exp.mpr (by linarith)
    constructor <;> linarith
  change Real.exp (-s*d) ≤ (coshRadius z)^(-s) ∧
    (coshRadius z)^(-s) ≤ (2:ℝ)^s * Real.exp (-s*d)
  rw [hExp,coshRadius_eq]
  constructor
  · exact Real.rpow_le_rpow_of_nonpos (Real.cosh_pos _) hc.2 (neg_nonpos.mpr hs)
  · calc
      _ ≤ (Real.exp d/2)^(-s) :=
        Real.rpow_le_rpow_of_nonpos (div_pos (Real.exp_pos _) two_pos) hc.1 (neg_nonpos.mpr hs)
      _ = _ := by
        rw [Real.div_rpow (Real.exp_pos _).le two_pos.le,Real.rpow_neg two_pos.le,div_inv_eq_mul,mul_comm]

#print axioms positiveLaplacian_coshPoincareKernel
#print axioms coshPoincareKernel_comparison

end WP.V5.Spectral.PattersonSullivan
