import Mathlib

/-! Genuine global Fermi coordinates on the existing upper half-plane.
The longitudinal variable is physical length s, before theta=s/ell.
-/

noncomputable section

open scoped UpperHalfPlane

namespace WP.V5.Stage1.FermiCollar

/-- This is an actual point of H², not an abstract model collar point. -/
def fermiPoint (r s : ℝ) : ℍ :=
  ⟨⟨Real.exp s * Real.sinh r / Real.cosh r, Real.exp s / Real.cosh r⟩,
    div_pos (Real.exp_pos s) (Real.cosh_pos r)⟩

def fermiCoordinates (z : ℍ) : ℝ × ℝ :=
  (Real.arsinh (z.re / z.im),
    Real.log z.im + Real.log (Real.cosh (Real.arsinh (z.re / z.im))))

theorem fermiPoint_slope (r s : ℝ) :
    (fermiPoint r s).re / (fermiPoint r s).im = Real.sinh r := by
  change (Real.exp s * Real.sinh r / Real.cosh r) /
    (Real.exp s / Real.cosh r) = _
  field_simp

theorem fermiCoordinates_point (r s : ℝ) : fermiCoordinates (fermiPoint r s) = (r, s) := by
  unfold fermiCoordinates
  rw [fermiPoint_slope, Real.arsinh_sinh]
  apply Prod.ext
  · rfl
  · change Real.log (Real.exp s / Real.cosh r) + Real.log (Real.cosh r) = s
    rw [Real.log_div (Real.exp_ne_zero s) (ne_of_gt (Real.cosh_pos r)), Real.log_exp]
    ring

theorem fermiPoint_coordinates (z : ℍ) :
    fermiPoint (fermiCoordinates z).1 (fermiCoordinates z).2 = z := by
  have he : Real.exp ((fermiCoordinates z).2) =
      z.im * Real.cosh ((fermiCoordinates z).1) := by
    change Real.exp (Real.log z.im +
      Real.log (Real.cosh (Real.arsinh (z.re / z.im)))) = _
    rw [Real.exp_add, Real.exp_log z.im_pos,
      Real.exp_log (Real.cosh_pos (Real.arsinh (z.re / z.im)))]
    rfl
  have hs : Real.sinh ((fermiCoordinates z).1) = z.re / z.im := Real.sinh_arsinh _
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change Real.exp ((fermiCoordinates z).2) * Real.sinh ((fermiCoordinates z).1) /
      Real.cosh ((fermiCoordinates z).1) = z.re
    rw [he, hs]
    field_simp
  · change Real.exp ((fermiCoordinates z).2) / Real.cosh ((fermiCoordinates z).1) = z.im
    rw [he]
    exact mul_div_cancel_right₀ _ (ne_of_gt (Real.cosh_pos _))

/-- The actual chart is globally invertible; no selected inverse is postulated. -/
def fermiChart : ℍ ≃ₜ ℝ × ℝ where
  toFun := fermiCoordinates
  invFun p := fermiPoint p.1 p.2
  left_inv := fermiPoint_coordinates
  right_inv p := fermiCoordinates_point p.1 p.2
  continuous_toFun := by
    have hq : Continuous (fun z : ℍ => z.re / z.im) :=
      UpperHalfPlane.continuous_re.div UpperHalfPlane.continuous_im
        (fun z => z.im_ne_zero)
    have hr : Continuous (fun z : ℍ => Real.arsinh (z.re / z.im)) :=
      Real.continuous_arsinh.comp hq
    exact hr.prodMk ((UpperHalfPlane.continuous_im.log (fun z => z.im_ne_zero)).add
      ((Real.continuous_cosh.comp hr).log (fun z => ne_of_gt (Real.cosh_pos _))))
  continuous_invFun := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun p : ℝ × ℝ =>
      (⟨Real.exp p.2 * Real.sinh p.1 / Real.cosh p.1,
        Real.exp p.2 / Real.cosh p.1⟩ : ℂ))
    have hx : Continuous (fun p : ℝ × ℝ =>
        Real.exp p.2 * Real.sinh p.1 / Real.cosh p.1) :=
      ((Real.continuous_exp.comp continuous_snd).mul
        (Real.continuous_sinh.comp continuous_fst)).div
        (Real.continuous_cosh.comp continuous_fst) (fun p => ne_of_gt (Real.cosh_pos _))
    have hy : Continuous (fun p : ℝ × ℝ => Real.exp p.2 / Real.cosh p.1) :=
      (Real.continuous_exp.comp continuous_snd).div
        (Real.continuous_cosh.comp continuous_fst) (fun p => ne_of_gt (Real.cosh_pos _))
    convert (Complex.continuous_ofReal.comp hx).add
      ((Complex.continuous_ofReal.comp hy).mul
        (continuous_const : Continuous (fun _ : ℝ × ℝ => Complex.I))) using 1
    funext p
    apply Complex.ext <;>
      simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_add, add_zero, sub_zero]

/-- A physical shift by L is the genuine positive dilation exp(L) on H². -/
theorem fermiPoint_shift (r s L : ℝ) :
    fermiPoint r (s + L) =
      (⟨Real.exp L, Real.exp_pos L⟩ : {x : ℝ // 0 < x}) • fermiPoint r s := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · rw [show (↑((⟨Real.exp L, Real.exp_pos L⟩ : {x : ℝ // 0 < x}) •
        fermiPoint r s) : ℂ).re = Real.exp L * (fermiPoint r s).re by
        exact UpperHalfPlane.pos_real_re _ _]
    change Real.exp (s + L) * Real.sinh r / Real.cosh r =
      Real.exp L * (Real.exp s * Real.sinh r / Real.cosh r)
    rw [Real.exp_add]
    ring
  · rw [show (↑((⟨Real.exp L, Real.exp_pos L⟩ : {x : ℝ // 0 < x}) •
        fermiPoint r s) : ℂ).im = Real.exp L * (fermiPoint r s).im by
        exact UpperHalfPlane.pos_real_im _ _]
    change Real.exp (s + L) / Real.cosh r =
      Real.exp L * (Real.exp s / Real.cosh r)
    rw [Real.exp_add]
    ring

/-- Period one means a physical longitudinal shift of exactly ell. -/
theorem fermiPoint_period_one (ell r theta : ℝ) :
    fermiPoint r (ell * (theta + 1)) =
      (⟨Real.exp ell, Real.exp_pos ell⟩ : {x : ℝ // 0 < x}) •
        fermiPoint r (ell * theta) := by
  rw [show ell * (theta + 1) = ell * theta + ell by ring]
  exact fermiPoint_shift r (ell * theta) ell

end WP.V5.Stage1.FermiCollar
