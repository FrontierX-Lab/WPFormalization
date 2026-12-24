import Papers.WP.Proof.Geometry.ActualContactWaistWordLength
import Papers.WP.Proof.Geometry.ActualFirstExteriorArcEndpoints.ClosestFoot

/-! The signed Fermi angular difference at a returning contact is the
actual period displacement between the closest points on the original waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.V5.Stage1.FirstExteriorArc

private theorem upperHalfPlane_norm_eq_height_mul_slopeFactor (z : ℍ) :
    ‖(z : ℂ)‖ = z.im * Real.sqrt (1 + (z.re / z.im) ^ 2) := by
  have hS : 0 ≤ 1 + (z.re / z.im) ^ 2 := by positivity
  have hsqrt := Real.sq_sqrt hS
  have hm : z.im * (z.re / z.im) = z.re := mul_div_cancel₀ _ z.im_ne_zero
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg z.im_pos.le (Real.sqrt_nonneg _))).mp
  rw [Complex.sq_norm,Complex.normSq_apply,mul_pow,hsqrt]
  have hEq : z.im^2 * (z.re / z.im)^2 = z.re^2 := by rw [← mul_pow,hm]
  change z.re * z.re + z.im * z.im = z.im^2 * (1 + (z.re / z.im)^2)
  nlinarith only [hEq]

/-- The normalized longitudinal coordinate is the actual angular
position of its closest foot, at all signed depths. -/
theorem actual_fermi_longitudinal_eq_closest_foot
    (G : SL(2, ℝ)) (hG : 2 < |Matrix.trace G.val|) (x : ℍ) (u : ℝ)
    (hx : ∀ t, dist (hyperbolicAxis G hG u) x ≤ dist (hyperbolicAxis G hG t) x) :
    (axialFermiChart G hG x).2 = u / translationLength G := by
  let P := conjugator G hG
  let y : ℍ := P⁻¹ • x
  have hNorm : ‖(y : ℂ)‖ = Real.exp u := closest_framed_axis_norm P u x hx
  have hYr : ‖(y : ℂ)‖ = y.im * Real.cosh (Real.arsinh (y.re / y.im)) := by
    rw [Real.cosh_arsinh,upperHalfPlane_norm_eq_height_mul_slopeFactor]
  have hLog := congrArg Real.log (hYr.symm.trans hNorm)
  rw [Real.log_mul y.im_ne_zero (Real.cosh_pos _).ne',Real.log_exp] at hLog
  rw [axialFermiChart_formula]
  change (Real.log y.im + Real.log (Real.cosh (Real.arsinh (y.re / y.im)))) /
    translationLength G = _
  rw [hLog]

/-- The Fermi angular coordinates at two points on the same signed front
have the same difference as the two original foot parameters. -/
theorem actual_fermi_angular_difference_eq_closest_feet
    (G : SL(2, ℝ)) (hG : 2 < |Matrix.trace G.val|) (x y : ℍ) (u v : ℝ)
    (hx : ∀ t, dist (hyperbolicAxis G hG u) x ≤ dist (hyperbolicAxis G hG t) x)
    (hy : ∀ t, dist (hyperbolicAxis G hG v) y ≤ dist (hyperbolicAxis G hG t) y)
    (hSide : (coordinates G hG x).1 = (coordinates G hG y).1) :
    (coordinates G hG x).2 - (coordinates G hG y).2 = u-v := by
  let P := conjugator G hG
  let x' : ℍ := P⁻¹ • x
  let y' : ℍ := P⁻¹ • y
  have hxN : ‖(x' : ℂ)‖ = Real.exp u := closest_framed_axis_norm P u x hx
  have hyN : ‖(y' : ℂ)‖ = Real.exp v := closest_framed_axis_norm P v y hy
  let k := Real.sqrt (1 + (x'.re / x'.im)^2)
  have hk : 0 < k := Real.sqrt_pos.mpr (by positivity : 0 < 1 + (x'.re / x'.im)^2)
  have hSlope : x'.re / x'.im = y'.re / y'.im := hSide
  have hxF : ‖(x' : ℂ)‖ = x'.im*k := upperHalfPlane_norm_eq_height_mul_slopeFactor x'
  have hyF : ‖(y' : ℂ)‖ = y'.im*k := by
    rw [upperHalfPlane_norm_eq_height_mul_slopeFactor]
    change y'.im * Real.sqrt (1 + (y'.re / y'.im)^2) =
      y'.im * Real.sqrt (1 + (x'.re / x'.im)^2)
    rw [hSlope]
  change Real.log x'.im - Real.log y'.im = _
  have hX := congrArg Real.log (hxF.symm.trans hxN)
  have hY := congrArg Real.log (hyF.symm.trans hyN)
  rw [Real.log_mul x'.im_ne_zero hk.ne',Real.log_exp] at hX
  rw [Real.log_mul y'.im_ne_zero hk.ne',Real.log_exp] at hY
  linarith only [hX,hY]

end WP.V5.Stage1.FermiCollar
