import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevAiryCoordinate

/-! The original shifted Kapaev phase on the two exterior Airy rays. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set PainleveInfinityActual PainlevePhaseInverseActual

/-- The principal half-angle on either of the two left Airy rays. -/
def kapaevAiryLeftHalfDirection (ε : ℝ) : ℂ := 1 / 2 + ((ε * Real.sqrt 3 / 2 : ℝ) : ℂ) * I

/-- The actual left ray in the original spectral variable, using the square-root radius. -/
def kapaevAiryLeftRay (a ε s : ℝ) : ℂ :=
  ((s : ℂ) * kapaevAiryLeftHalfDirection ε) ^ 2 - 2 * (a : ℂ)

private lemma kapaevAiryLeftHalfDirection_sq_re {ε : ℝ} (hε : ε ^ 2 = 1) :
    ((kapaevAiryLeftHalfDirection ε) ^ 2).re = -(1 / 2 : ℝ) := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h : (ε * Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by rw [div_pow, mul_pow, hε, hs]; norm_num
  rw [pow_two]
  norm_num [kapaevAiryLeftHalfDirection, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im]
  nlinarith only [h]

lemma kapaevAiryLeftHalfDirection_cubed {ε : ℝ} (hε : ε ^ 2 = 1) :
    (kapaevAiryLeftHalfDirection ε) ^ 3 = -1 := by
  let y := ε * Real.sqrt 3 / 2
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h : y ^ 2 = (3 / 4 : ℝ) := by
    dsimp [y]
    rw [div_pow, mul_pow, hε, hs]
    norm_num
  have hc : (y : ℂ) ^ 2 = 3 / 4 := by
    rw [← Complex.ofReal_pow, h]
    norm_num
  change ((1 / 2 : ℂ) + (y : ℂ) * I) ^ 3 = -1
  have hI := Complex.I_sq
  calc
    _ = 1 / 8 + 3 / 4 * (y : ℂ) * I + 3 / 2 * (y : ℂ) ^ 2 * I ^ 2 +
        (y : ℂ) * (y : ℂ) ^ 2 * I * I ^ 2 := by ring
    _ = _ := by rw [hc, hI]; ring

/-- The literal rays move to the left of the actual turning point in the full contour. -/
theorem kapaevAiryLeftRay_re {a ε s : ℝ} (hε : ε ^ 2 = 1) :
    (kapaevAiryLeftRay a ε s).re = -2 * a - s ^ 2 / 2 := by
  rw [kapaevAiryLeftRay, sub_re, mul_pow, ← ofReal_pow, re_ofReal_mul,
    kapaevAiryLeftHalfDirection_sq_re hε]
  norm_num [Complex.mul_re]
  ring

/-- The exact original phase has positive real part on each left ray. -/
theorem kapaevG_re_airy_left_ray {a ε s : ℝ} (hε : ε ^ 2 = 1) (hs : 0 < s) :
    (kapaevG a (kapaevAiryLeftRay a ε s)).re = (2 / 5 : ℝ) * s ^ 5 + 4 * a * s ^ 3 := by
  let w := kapaevAiryLeftHalfDirection ε
  have hW : w.re = 1 / 2 := by
    simp [w, kapaevAiryLeftHalfDirection, Complex.mul_re]
  have hRe : 0 < ((s : ℂ) * w).re := by
    rw [Complex.re_ofReal_mul, hW]
    positivity
  have hCube : ((s : ℂ) * w) ^ 3 = -((s : ℂ) ^ 3) := by
    rw [mul_pow, kapaevAiryLeftHalfDirection_cubed hε, mul_neg_one]
  have hPower : ((s : ℂ) * w) ^ 5 = -((s : ℂ) ^ 5 * w ^ 2) := by
    rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, hCube, mul_pow]
    ring
  rw [kapaevG_root_form, kapaevAiryLeftRay, sub_add_cancel, branchRoot_square_of_re_pos hRe,
    hPower, hCube, sub_re]
  have hwSq : (w ^ 2).re = -(1 / 2 : ℝ) := kapaevAiryLeftHalfDirection_sq_re hε
  have h₅ : ((4 / 5 : ℂ) * (-((s : ℂ) ^ 5 * w ^ 2))).re = (2 / 5 : ℝ) * s ^ 5 := by
    have h : (4 / 5 : ℂ) * (-((s : ℂ) ^ 5 * w ^ 2)) =
        ((-(4 / 5 : ℝ) * s ^ 5 : ℝ) : ℂ) * w ^ 2 := by
      push_cast
      ring
    rw [h, re_ofReal_mul, hwSq]
    ring
  have h₃ : (4 * (a : ℂ) * (-((s : ℂ) ^ 3))).re = -4 * a * s ^ 3 := by
    have h : 4 * (a : ℂ) * (-((s : ℂ) ^ 3)) = ((-4 * a * s ^ 3 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h, ofReal_re]
  rw [h₅, h₃]
  ring

/-- The exact exterior jump weight on either left ray has Gaussian or faster
suppression outside every fixed original turning radius. -/
theorem norm_kapaevAiryLeftRay_exponential {a ε s : ℝ} (hε : ε ^ 2 = 1) (hs : 0 < s) :
    ‖Complex.exp (-2 * kapaevG a (kapaevAiryLeftRay a ε s))‖ =
      Real.exp (-(4 / 5 : ℝ) * s ^ 5 - 8 * a * s ^ 3) := by
  rw [Complex.norm_exp]
  congr 1
  have hg := kapaevG_re_airy_left_ray (a := a) hε hs
  norm_num [Complex.mul_re, hg]
  ring

/-- The full left-ray exponential has a uniform Gaussian majorant on the exterior tail. -/
theorem norm_kapaevAiryLeftRay_exponential_le {a ε s : ℝ} (ha : 0 ≤ a)
    (hε : ε ^ 2 = 1) (hs : 1 ≤ s) :
    ‖Complex.exp (-2 * kapaevG a (kapaevAiryLeftRay a ε s))‖ ≤
      Real.exp (-8 * a) * Real.exp (-(4 / 5 : ℝ) * s ^ 2) := by
  rw [norm_kapaevAiryLeftRay_exponential hε (zero_lt_one.trans_le hs),
    ← Real.exp_add, Real.exp_le_exp]
  have h₁ : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ hs (by norm_num)
  have h₂ : 1 ≤ s ^ 3 := one_le_pow₀ hs
  nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ ha]

end WP.Analysis.PainleveKapaevSaddleActual
