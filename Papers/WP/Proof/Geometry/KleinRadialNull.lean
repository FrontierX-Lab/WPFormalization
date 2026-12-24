import Papers.WP.Proof.Geometry.ActualDirichletCenterFan

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.CenterFans

def radialQuadraticA (c a : ℂ) : ℝ :=
  (a - c).re * (1 - c.im) + (a - c).im * c.re

def radialQuadraticB (c a : ℂ) : ℝ := -2 * (a - c).im

def radialQuadraticC (c a : ℂ) : ℝ :=
  -(a - c).re * (1 + c.im) + (a - c).im * c.re

theorem radialKlein_polynomial (c a : ℂ) (z : ℍ) :
    kleinDenom z * ((a - c).re * (klein z - c).im -
      (a - c).im * (klein z - c).re) =
      radialQuadraticA c a * (z.re ^ 2 + z.im ^ 2) +
        radialQuadraticB c a * z.re + radialQuadraticC c a := by
  dsimp only [klein, radialQuadraticA, radialQuadraticB, radialQuadraticC,
    Complex.sub_re, Complex.sub_im, kleinDenom]
  field_simp
  ring

theorem radialQuadratic_nontrivial (o : ℍ) (a : ℂ) (ha : a - klein o ≠ 0) :
    radialQuadraticA (klein o) a ≠ 0 ∨ radialQuadraticB (klein o) a ≠ 0 := by
  have him : (klein o).im < 1 := (Complex.im_le_norm _).trans_lt (klein_norm_lt_one o)
  by_contra! hn
  have hdI : (a - klein o).im = 0 := by
    dsimp only [radialQuadraticB] at hn
    linarith [hn.2]
  have hdR : (a - klein o).re = 0 := by
    have h := hn.1
    dsimp only [radialQuadraticA] at h
    rw [hdI, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (by linarith)
  exact ha (Complex.ext (by simpa using hdR) (by simpa using hdI))

theorem radial_preimage_eq_quadratic (c a : ℂ) :
    klein ⁻¹' radialLine c a =
      {z : ℍ | radialQuadraticA c a * (z.re ^ 2 + z.im ^ 2) +
        radialQuadraticB c a * z.re + radialQuadraticC c a = 0} := by
  ext z
  simp only [mem_ofPred_eq]
  have h := radialKlein_polynomial c a z
  have hd := (kleinDenom_pos z).ne'
  change (_ = 0) ↔ _
  rw [← h, mul_eq_zero]
  simp only [hd, false_or]

/-- The true radial preimage is a genuine vertical line or a real-centered semicircle
of positive radius. Nullity below is proved for these original Poincare curves. -/
theorem radial_preimage_vertical_or_semicircle (o : ℍ) (a : ℂ) (ha : a - klein o ≠ 0) :
    (∃ x : ℝ, klein ⁻¹' radialLine (klein o) a = {z : ℍ | z.re = x}) ∨
      ∃ c R : ℝ, 0 < R ∧ klein ⁻¹' radialLine (klein o) a =
        {z : ℍ | (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2} := by
  let A := radialQuadraticA (klein o) a
  let B := radialQuadraticB (klein o) a
  let C := radialQuadraticC (klein o) a
  have hAB : A ≠ 0 ∨ B ≠ 0 := radialQuadratic_nontrivial o a ha
  have ho : A * (o.re ^ 2 + o.im ^ 2) + B * o.re + C = 0 := by
    have h := radialKlein_polynomial (klein o) a o
    simpa only [sub_self, Complex.zero_re, Complex.zero_im, mul_zero, sub_zero] using h.symm
  rw [radial_preimage_eq_quadratic]
  change (∃ x, {z : ℍ | A * (z.re ^ 2 + z.im ^ 2) + B * z.re + C = 0} = _) ∨ _
  by_cases hA : A = 0
  · left
    have hB := hAB.resolve_left (not_not.mpr hA)
    refine ⟨-C / B, ?_⟩
    ext z
    simp only [mem_ofPred_eq]
    rw [hA, zero_mul, zero_add, eq_div_iff hB]
    constructor <;> intro h <;> nlinarith
  · right
    let c := -B / (2 * A)
    let R := Real.sqrt ((o.re - c) ^ 2 + o.im ^ 2)
    have hc : 2 * A * c = -B := by dsimp only [c]; field_simp
    have hR : R ^ 2 = (o.re - c) ^ 2 + o.im ^ 2 := Real.sq_sqrt (by positivity)
    refine ⟨c, R, Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (o.re - c), o.im_pos]), ?_⟩
    ext z
    simp only [mem_ofPred_eq]
    rw [hR]
    have he : A * (z.re ^ 2 + z.im ^ 2) + B * z.re + C =
        A * (((z.re - c) ^ 2 + z.im ^ 2) - ((o.re - c) ^ 2 + o.im ^ 2)) := by
      linear_combination ho + (z.re - o.re) * hc
    rw [he, mul_eq_zero, sub_eq_zero]
    simp only [hA, false_or]

/-- Original hyperbolic area nullity, from the accepted actual semicircle/vertical theorem,
not from transport of Euclidean nullity through a Klein homeomorphism. -/
theorem volume_klein_radialLine (o : ℍ) (a : ℂ) (ha : a - klein o ≠ 0) :
    volume (klein ⁻¹' radialLine (klein o) a) = 0 := by
  rcases radial_preimage_vertical_or_semicircle o a ha with ⟨x, hx⟩ | ⟨c, R, hR, he⟩
  · rw [hx]
    exact volume_vertical_line x
  · rw [he]
    exact volume_semicircle c R hR.le

end WP.Geometry.CenterFans
