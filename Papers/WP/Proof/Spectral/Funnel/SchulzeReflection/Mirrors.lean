import Papers.WP.Proof.Spectral.Funnel.SchulzeReflection.Reflections

/-! The actual fixed loci and their source-normalized circle parameters.
This does not infer an analytic bound from an arbitrary topological pants. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.SchulzeReflection
open WP.V5.Task2.CriticalMoving Set
open scoped MatrixGroups UpperHalfPlane

theorem lowerParameter_pos (s : ℝ) : 0 < lowerParameter s := by
  exact div_pos (sq_pos_of_pos (rho_pos s)) (by norm_num)

theorem mirror1_apply (s : ℝ) (z : ℍ) :
    ((mirror1 s • z : ℍ) : ℂ) =
      starRingEnd ℂ z / ((lowerParameter s : ℂ) * starRingEnd ℂ z - 1) := by
  rw [UpperHalfPlane.coe_smul, UpperHalfPlane.σ]
  have hd : ¬0 < (mirror1 s).det.val := by
    change ¬0 < Matrix.det (mirror1 s).val
    rw [mirror1_matrix]
    norm_num [Matrix.det_fin_two]
  rw [ite_eq_right hd]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, mirror1_matrix]
  norm_num
  rw [show -((lowerParameter s : ℂ) * starRingEnd ℂ (z : ℂ)) + 1 =
    -((lowerParameter s : ℂ) * starRingEnd ℂ (z : ℂ) - 1) by ring]
  exact neg_div_neg_eq _ _

theorem mirror1_apply_radius (s : ℝ) (z : ℍ) :
    ((mirror1 s • z : ℍ) : ℂ) = (radius s : ℂ) +
      (radius s : ℂ) ^ 2 / (starRingEnd ℂ z - (radius s : ℂ)) := by
  have hq : (radius s : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (radius_pos s)
  have hd : starRingEnd ℂ (z : ℂ) - (radius s : ℂ) ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.ofReal_im,
      sub_zero, Complex.zero_im] at hh
    change -z.im = 0 at hh
    linarith [z.im_pos]
  rw [mirror1_apply, ← radius_inv, Complex.ofReal_inv]
  field_simp
  ring

theorem mirror3_fixed (z : ℍ) : mirror3 • z = z ↔ z.re = 0 := by
  rw [← UpperHalfPlane.coe_inj, mirror3_apply]
  constructor
  · intro h
    have hh := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.conj_re] at hh
    change -z.re = z.re at hh
    linarith
  · intro h
    apply Complex.ext
    · simp [h]
    · simp

theorem mirror2_fixed (z : ℍ) : mirror2 • z = z ↔ z.re = 1 := by
  rw [← UpperHalfPlane.coe_inj, mirror2_apply]
  constructor
  · intro h
    have hh := congrArg Complex.re h
    norm_num at hh
    change 2 - z.re = z.re at hh
    linarith
  · intro h
    apply Complex.ext <;> norm_num [h]

theorem mirror3_isometry : Isometry (fun z : ℍ => mirror3 • z) := by
  apply Isometry.of_dist_eq
  intro z w
  apply Real.cosh_injOn dist_nonneg dist_nonneg
  rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist']
  have hz := mirror3_apply z
  have hw := mirror3_apply w
  have hzre := congrArg Complex.re hz
  have hzim := congrArg Complex.im hz
  have hwre := congrArg Complex.re hw
  have hwim := congrArg Complex.im hw
  simp only [Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
    neg_neg] at hzre hzim hwre hwim
  change (mirror3 • z).re = -z.re at hzre
  change (mirror3 • z).im = z.im at hzim
  change (mirror3 • w).re = -w.re at hwre
  change (mirror3 • w).im = w.im at hwim
  rw [hzre, hzim, hwre, hwim]
  ring

theorem gl_SL_action (g : SL(2, ℝ)) (z : ℍ) :
    Matrix.SpecialLinearGroup.toGL g • z = g • z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos (by simp), UpperHalfPlane.coe_specialLinearGroup_apply]
  rfl

theorem mirror2_isometry : Isometry (fun z : ℍ => mirror2 • z) := by
  have he : (fun z : ℍ => mirror2 • z) =
      (fun z : ℍ => parabolicA 2 • z) ∘ (fun z : ℍ => mirror3 • z) := by
    funext z
    rw [mirror2, mul_smul, gl_SL_action]
    rfl
  rw [he]
  exact (isometry_smul ℍ (parabolicA 2)).comp mirror3_isometry

theorem mirror1_isometry (s : ℝ) : Isometry (fun z : ℍ => mirror1 s • z) := by
  have he : (fun z : ℍ => mirror1 s • z) =
      (fun z : ℍ => parabolicB (-lowerParameter s) • z) ∘ (fun z : ℍ => mirror3 • z) := by
    funext z
    rw [mirror1, mul_smul, gl_SL_action]
    rfl
  rw [he]
  exact (isometry_smul ℍ (parabolicB (-lowerParameter s))).comp mirror3_isometry

theorem mirror1_fixed_algebra (s : ℝ) (z : ℍ) : mirror1 s • z = z ↔
    lowerParameter s * (z.re ^ 2 + z.im ^ 2) = 2 * z.re := by
  have hn : (lowerParameter s : ℂ) * starRingEnd ℂ (z : ℂ) - 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.conj_im, Complex.one_im,
      sub_zero, Complex.zero_im] at hh
    have hp := mul_pos (lowerParameter_pos s) z.im_pos
    change lowerParameter s * -z.im = 0 at hh
    nlinarith
  rw [← UpperHalfPlane.coe_inj, mirror1_apply, div_eq_iff hn]
  constructor
  · intro h
    have hh := congrArg Complex.re h
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im, zero_mul, add_zero, sub_zero] at hh
    change z.re = z.re * (lowerParameter s * z.re - 1) - z.im * (lowerParameter s * -z.im) at hh
    nlinarith
  · intro h
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, zero_mul, add_zero, sub_zero]
      change z.re = z.re * (lowerParameter s * z.re - 1) - z.im * (lowerParameter s * -z.im)
      nlinarith
    · simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.one_im, zero_mul, add_zero, sub_zero]
      ring

theorem mirror1_fixed_circle (s : ℝ) (z : ℍ) : mirror1 s • z = z ↔
    (z.re - radius s) ^ 2 + z.im ^ 2 = radius s ^ 2 := by
  rw [mirror1_fixed_algebra]
  have hbr := lowerParameter_mul_radius s
  constructor
  · intro h
    have he : z.re ^ 2 + z.im ^ 2 = 2 * radius s * z.re := by
      calc
        _ = (lowerParameter s * radius s) * (z.re ^ 2 + z.im ^ 2) := by rw [hbr]; ring
        _ = radius s * (lowerParameter s * (z.re ^ 2 + z.im ^ 2)) := by ring
        _ = 2 * radius s * z.re := by rw [h]; ring
    nlinarith
  · intro h
    have he : z.re ^ 2 + z.im ^ 2 = 2 * radius s * z.re := by nlinarith
    rw [he]
    calc
      _ = 2 * (lowerParameter s * radius s) * z.re := by ring
      _ = 2 * z.re := by rw [hbr]; ring

theorem circle_strictly_left (s : ℝ) (hs : 0 < s) (z : ℍ)
    (hz : mirror1 s • z = z) : 0 < z.re ∧ z.re < 1 := by
  have h := (mirror1_fixed_circle s z).mp hz
  have hq := radius_pos s
  have hqh := radius_lt_half s hs
  have hy : 0 < z.im ^ 2 := sq_pos_of_pos z.im_pos
  constructor <;> nlinarith [sq_nonneg (z.re - 2 * radius s)]

end WP.V5.Spectral.SchulzeReflection
