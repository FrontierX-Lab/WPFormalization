import Papers.WP.Proof.Geometry.HyperbolicSmooth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The two real asymptotic slope coefficients of an actual conjugate dilation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicBoundary

/-- The signed slope in the physical upper-half-plane chart after scaling. -/
def mobiusDilationSlope (A : SL(2,ℝ)) (z : ℍ) (t : ℝ) : ℝ :=
  let w := A • ((⟨Real.exp t, Real.exp_pos t⟩ : {x : ℝ // 0 < x}) • z)
  w.re/w.im

/-- Both leading terms of the true physical slope are products of entries
in the corresponding two columns of the original Möbius frame. -/
theorem mobiusDilationSlope_eq (A : SL(2,ℝ)) (z : ℍ) (t : ℝ) :
    mobiusDilationSlope A z t =
      (A 0 0*A 1 0*(z.re^2+z.im^2)/z.im)*Real.exp t +
        (A 0 0*A 1 1+A 0 1*A 1 0)*z.re/z.im +
        (A 0 1*A 1 1/z.im)*Real.exp (-t) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  let u := (⟨Real.exp t, Real.exp_pos t⟩ : {x : ℝ // 0 < x}) • z
  have hure : u.re = Real.exp t*z.re := UpperHalfPlane.pos_real_re _ _
  have huim : u.im = Real.exp t*z.im := UpperHalfPlane.pos_real_im _ _
  have hre := UpperHalfPlane.re_smul g u
  rw [Complex.div_re] at hre
  have him := UpperHalfPlane.im_smul_eq_div_normSq g u
  have hg : g.det.val = 1 := by simp [g]
  rw [hg,abs_one,one_mul] at him
  have hn := (Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero g u)).ne'
  change (g • u).re/(g • u).im = _
  rw [hre,him,← add_div,div_div_div_cancel_right₀ hn]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    zero_mul, sub_zero, add_zero, show ∀ i j, g i j = A i j from fun _ _ => rfl,
    hure,huim,Real.exp_neg]
  field_simp [Real.exp_ne_zero t,z.im_ne_zero]
  ring

/-- At the expanding end the slope divided by its dilation converges to
the coefficient of the first real column times a strictly positive factor. -/
theorem mobiusDilationSlope_div_exp_atTop (A : SL(2,ℝ)) (z : ℍ) :
    Tendsto (fun t : ℝ => mobiusDilationSlope A z t / Real.exp t) atTop
      (𝓝 (A 0 0*A 1 0*(z.re^2+z.im^2)/z.im)) := by
  let a := A 0 0*A 1 0*(z.re^2+z.im^2)/z.im
  let b := (A 0 0*A 1 1+A 0 1*A 1 0)*z.re/z.im
  let c := A 0 1*A 1 1/z.im
  have hInv : Tendsto (fun t : ℝ => (Real.exp t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop
  have h := ((hInv.const_mul b).const_add a).add ((hInv.mul hInv).const_mul c)
  convert h using 1
  · funext t
    rw [mobiusDilationSlope_eq,Real.exp_neg]
    dsimp [a,b,c]
    field_simp [Real.exp_ne_zero t]
  · simp [a]

/-- When the first column lies on the normalized ideal axis, its slope
stays bounded even for an arbitrary initial point of the actual orbit. -/
theorem mobiusDilationSlope_atTop_of_column_product_zero (A : SL(2,ℝ)) (z : ℍ)
    (hA : A 0 0*A 1 0 = 0) : Tendsto (mobiusDilationSlope A z) atTop
      (𝓝 ((A 0 0*A 1 1+A 0 1*A 1 0)*z.re/z.im)) := by
  let b := (A 0 0*A 1 1+A 0 1*A 1 0)*z.re/z.im
  let c := A 0 1*A 1 1/z.im
  have hInv : Tendsto (fun t : ℝ => (Real.exp t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop
  have h := (hInv.const_mul c).const_add b
  convert h using 1
  · funext t
    rw [mobiusDilationSlope_eq,hA,Real.exp_neg]
    simp [b,c]
  · simp [b]

end WP.Geometry.HyperbolicBoundary
