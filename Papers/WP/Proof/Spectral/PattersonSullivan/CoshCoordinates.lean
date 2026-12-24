import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The literal cosh of Poincaré distance from the original basepoint, and
its first and second derivatives in the Euclidean upper-half-plane chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open scoped UpperHalfPlane Topology
open Set Filter

namespace WP.V5.Spectral.PattersonSullivan

def coshRadius (z : ℂ) : ℝ := (z.re^2+1)/(2*z.im) + z.im/2

def radialX (z : ℂ) : ℝ := z.re/z.im

def radialY (z : ℂ) : ℝ := 1/2 - (z.re^2+1)/(2*z.im^2)

def radialGradient (z : ℂ) : ℂ →L[ℝ] ℝ := radialX z • Complex.reCLM + radialY z • Complex.imCLM

def radialXX (z : ℂ) : ℝ := z.im⁻¹

def radialXY (z : ℂ) : ℝ := -z.re/z.im^2

def radialYY (z : ℂ) : ℝ := (z.re^2+1)/z.im^3

private theorem hasFDerivAt_re (z : ℂ) : HasFDerivAt Complex.re Complex.reCLM z :=
  Complex.reCLM.hasFDerivAt

private theorem hasFDerivAt_im (z : ℂ) : HasFDerivAt Complex.im Complex.imCLM z :=
  Complex.imCLM.hasFDerivAt

theorem coshRadius_eq (z : ℍ) : coshRadius z = Real.cosh (dist UpperHalfPlane.I z) := by
  rw [dist_comm,UpperHalfPlane.cosh_dist']
  simp only [UpperHalfPlane.I_re,UpperHalfPlane.I_im,sub_zero,mul_one]
  change ((z : ℂ).re^2+1)/(2*(z : ℂ).im) + (z : ℂ).im/2 = _
  have hy : (z : ℂ).im ≠ 0 := z.im_pos.ne'
  simp only [UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
  field_simp [hy]
  ring

theorem coshRadius_pos {z : ℂ} (hz : 0 < z.im) : 0 < coshRadius z :=
  (coshRadius_eq ⟨z,hz⟩).symm ▸ Real.cosh_pos _

theorem hasFDerivAt_coshRadius {z : ℂ} (hz : z.im ≠ 0) :
    HasFDerivAt coshRadius (radialGradient z) z := by
  have hx := hasFDerivAt_re z
  have hy := hasFDerivAt_im z
  have hInv := (hasDerivAt_inv (mul_ne_zero (by norm_num) hz)).comp_hasFDerivAt z (hy.const_mul 2)
  have h := (((hx.pow 2).add_const 1).mul hInv).add (hy.const_mul (1/2))
  convert h using 1
  · funext w
    change coshRadius w = (w.re^2+1)*(2*w.im)⁻¹+(1/2)*w.im
    simp only [coshRadius,div_eq_mul_inv]
    ring
  · ext v
    simp [radialGradient,radialX,radialY]
    field_simp [hz]
    ring

theorem hasFDerivAt_radialX {z : ℂ} (hz : z.im ≠ 0) :
    HasFDerivAt radialX (radialXX z • Complex.reCLM + radialXY z • Complex.imCLM) z := by
  have hInv := (hasDerivAt_inv hz).comp_hasFDerivAt z (hasFDerivAt_im z)
  have h := (hasFDerivAt_re z).mul hInv
  convert h using 1
  · funext w
    exact div_eq_mul_inv _ _
  · ext v
    simp [radialXX,radialXY]
    field_simp [hz]
    ring

theorem hasFDerivAt_radialY {z : ℂ} (hz : z.im ≠ 0) :
    HasFDerivAt radialY (radialXY z • Complex.reCLM + radialYY z • Complex.imCLM) z := by
  have hX := ((hasFDerivAt_re z).pow 2).add_const 1
  have hY := ((hasFDerivAt_im z).pow 2).const_mul 2
  have hInv := (hasDerivAt_inv (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz))).comp_hasFDerivAt z hY
  have h := (hasFDerivAt_const (c := (1:ℝ)/2) z).sub (hX.mul hInv)
  convert h using 1
  · funext w
    change radialY w = 1/2-(w.re^2+1)*(2*w.im^2)⁻¹
    simp only [radialY,div_eq_mul_inv]
  · ext v
    simp [radialXY,radialYY]
    field_simp [hz]

theorem radialGradient_squared {z : ℂ} (hz : z.im ≠ 0) :
    z.im^2 * (radialX z^2+radialY z^2) = coshRadius z^2-1 := by
  unfold radialX radialY coshRadius
  field_simp [hz]
  ring

theorem radialHessian_trace {z : ℂ} (hz : z.im ≠ 0) :
    z.im^2 * (radialXX z+radialYY z) = 2*coshRadius z := by
  unfold radialXX radialYY coshRadius
  field_simp [hz]
  ring

#print axioms coshRadius_eq
#print axioms hasFDerivAt_coshRadius
#print axioms radialGradient_squared

end WP.V5.Spectral.PattersonSullivan
