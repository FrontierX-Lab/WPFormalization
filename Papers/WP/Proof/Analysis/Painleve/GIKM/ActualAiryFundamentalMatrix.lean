import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualAiryContourIntegral

/-! Exact classical Airy constants and the actual original Airy fundamental matrix. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.ActualAiry
open Complex Set Filter Metric MeasureTheory Matrix
open WP.Analysis.PainleveKapaevActual WP.Analysis.PainleveSpectralActual
open scoped Topology Matrix.Norms.Elementwise ComplexConjugate

def airyGammaMoment (n : ℕ) : ℝ := ∫ r : ℝ in Ioi 0, r ^ n * Real.exp (-r ^ 3 / 3)

lemma airyMoment_at_zero (α : ℂ) (n : ℕ) :
    airyMoment α n 0 = ((-1 : ℂ) ^ n * α ^ (n + 1)) * (airyGammaMoment n : ℂ) := by
  have he : airyMomentKernel α n 0 = fun r : ℝ =>
      ((-1 : ℂ) ^ n * α ^ (n + 1)) * ((r ^ n * Real.exp (-r ^ 3 / 3) : ℝ) : ℂ) := by
    funext r
    dsimp [airyMomentKernel]
    rw [show -(r : ℂ) ^ 3 / 3 - 0 * α * r = ((-r ^ 3 / 3 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    push_cast
    ring
  rw [airyMoment, he, integral_const_mul, integral_complex_ofReal]
  rfl

lemma airyGammaMoment_value (n : ℕ) :
    airyGammaMoment n = (1 / 3 : ℝ) ^ (-((n : ℝ) + 1) / 3) * (1 / 3) *
      Real.Gamma (((n : ℝ) + 1) / 3) := by
  have hh := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 3) (q := (n : ℝ)) (b := (1 / 3 : ℝ))
    (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by norm_num)
  unfold airyGammaMoment
  convert! hh using 1
  congr 1
  funext r
  rw [Real.rpow_natCast, Real.rpow_ofNat]
  congr 1
  ring

lemma airyPlusRay_explicit : airyPlusRay = 1 / 2 + (Real.sqrt 3 : ℂ) / 2 * I := by
  rw [airyPlusRay, exp_mul_I]
  norm_cast
  simp only [Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  rfl

lemma airyMinusRay_explicit : airyMinusRay = 1 / 2 - (Real.sqrt 3 : ℂ) / 2 * I := by
  rw [airyMinusRay, exp_mul_I]
  norm_cast
  simp only [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

lemma airyGamma_reflection : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) =
    2 * Real.pi / Real.sqrt 3 := by
  have hh := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  have he : Real.pi * (1 / 3) = Real.pi / 3 := by ring
  norm_num only [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num] at hh
  rw [he, Real.sin_pi_div_three] at hh
  exact hh.trans (by ring)

lemma third_rpow_scaled (s : ℝ) : (1 / 3 : ℝ) ^ (-s) * (1 / 3) = (3 : ℝ) ^ (s - 1) := by
  rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_neg (by norm_num : (0 : ℝ)
    ≤ 3)]
  rw [show (3 : ℝ)⁻¹ = 3 ^ (-1 : ℝ) from (Real.rpow_neg_one 3).symm]
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  congr 1
  ring

lemma airyGammaMoment_zero : airyGammaMoment 0 =
    (3 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.Gamma (1 / 3) := by
  rw [airyGammaMoment_value]
  norm_num only [Nat.cast_zero, zero_add]
  rw [third_rpow_scaled]
  norm_num

lemma airyGammaMoment_one : airyGammaMoment 1 =
    (3 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.Gamma (2 / 3) := by
  rw [airyGammaMoment_value]
  norm_num only [Nat.cast_one, one_add_one_eq_two]
  rw [third_rpow_scaled]
  norm_num

lemma airy_initial_scalar_zero : Real.sqrt 3 / (2 * Real.pi) * airyGammaMoment 0 =
    1 / ((3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3)) := by
  have hG := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne'
  have h3 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (2 / 3 : ℝ)).ne'
  have hs := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hΓ := (eq_div_iff hs).mp airyGamma_reflection
  rw [airyGammaMoment_zero, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
  field_simp
  linear_combination hΓ

lemma airy_initial_scalar_one : -(Real.sqrt 3 / (2 * Real.pi)) * airyGammaMoment 1 =
    -1 / ((3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3)) := by
  have hG := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).ne'
  have h3 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (1 / 3 : ℝ)).ne'
  have hs := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hΓ := (eq_div_iff hs).mp airyGamma_reflection
  rw [airyGammaMoment_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
  field_simp
  linear_combination -hΓ

/-- Exact standard initial value, computed from the actual contour quadrature. -/
theorem actualAi_zero : actualAi 0 = ((1 / ((3 : ℝ) ^ (2 / 3 : ℝ) *
    Real.Gamma (2 / 3)) : ℝ) : ℂ) := by
  have he : actualAi 0 = ((Real.sqrt 3 / (2 * Real.pi) * airyGammaMoment 0 : ℝ) : ℂ) := by
    rw [actualAi, airyMoment_at_zero, airyMoment_at_zero, airyPlusRay_explicit,
      airyMinusRay_explicit]
    push_cast
    field_simp
    ring
  rw [he, airy_initial_scalar_zero]

theorem actualAiPrime_zero : actualAiPrime 0 = ((-1 / ((3 : ℝ) ^ (1 / 3 : ℝ) *
    Real.Gamma (1 / 3)) : ℝ) : ℂ) := by
  have he : actualAiPrime 0 = ((-(Real.sqrt 3 / (2 * Real.pi)) * airyGammaMoment 1 : ℝ) : ℂ) := by
    rw [actualAiPrime, airyMoment_at_zero, airyMoment_at_zero, airyPlusRay_explicit,
      airyMinusRay_explicit]
    push_cast
    field_simp
    ring
  rw [he, airy_initial_scalar_one]

def airyOmega : ℂ := airyPlusRay ^ 2
def airyPhase : ℂ := exp ((Real.pi / 6 : ℝ) * I)
def airyScale : ℂ := (Real.sqrt (2 * Real.pi) : ℂ)
def airyV1 (z : ℂ) : ℂ := airyScale * airyPhase * actualAi (airyOmega * z)
def airyV2 (z : ℂ) : ℂ := -airyScale * actualAi z
def airyV1Prime (z : ℂ) : ℂ := airyScale * airyPhase * airyOmega * actualAiPrime (airyOmega * z)
def airyV2Prime (z : ℂ) : ℂ := -airyScale * actualAiPrime z

def actualAiryPhi0 (z : ℂ) : Mat2 := !![airyV1Prime z, airyV2Prime z; airyV1 z, airyV2 z]
def actualAiryA (z : ℂ) : Mat2 := !![0, z; 1, 0]
def actualAiryPhi0Inverse (z : ℂ) : Mat2 := -Matrix.adjugate (actualAiryPhi0 z)

lemma airyOmega_exp : airyOmega = exp (((2 * Real.pi / 3 : ℝ) : ℂ) * I) := by
  rw [airyOmega, airyPlusRay, ← exp_nat_mul]
  congr 1
  push_cast
  ring

lemma airyOmega_cube : airyOmega ^ 3 = 1 := by
  rw [airyOmega, ← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, airyPlusRay_cube]
  norm_num

lemma airyOmega_explicit : airyOmega = -1 / 2 + (Real.sqrt 3 : ℂ) / 2 * I := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤
    3)
  rw [airyOmega, airyPlusRay_explicit]
  ring_nf
  rw [hs, I_sq]
  ring

lemma airyOmega_relation : 1 + airyOmega + airyOmega ^ 2 = 0 := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤
    3)
  rw [airyOmega_explicit]
  ring_nf
  rw [hs, I_sq]
  ring

lemma airyPhase_explicit : airyPhase = (Real.sqrt 3 : ℂ) / 2 + I / 2 := by
  rw [airyPhase, exp_mul_I]
  norm_cast
  simp only [Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast
  ring

lemma airyPhase_connection : airyPhase * (1 - airyOmega) = (Real.sqrt 3 : ℂ) := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤
    3)
  rw [airyPhase_explicit, airyOmega_explicit]
  ring_nf
  rw [hs, I_sq]
  ring

lemma airyScale_sq : airyScale ^ 2 = 2 * Real.pi := by
  dsimp [airyScale]
  exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)

lemma airyV1_hasDerivAt (z : ℂ) : HasDerivAt airyV1 (airyV1Prime z) z := by
  apply (((actualAi_hasDerivAt _).comp z ((hasDerivAt_id z).const_mul airyOmega)).const_mul
    (airyScale * airyPhase)).congr_deriv
  dsimp [airyV1Prime]
  ring
lemma airyV2_hasDerivAt (z : ℂ) : HasDerivAt airyV2 (airyV2Prime z) z :=
  (actualAi_hasDerivAt z).const_mul (-airyScale)
lemma airyV1Prime_hasDerivAt (z : ℂ) : HasDerivAt airyV1Prime (z * airyV1 z) z := by
  apply (((actualAiPrime_ode _).comp z ((hasDerivAt_id z).const_mul airyOmega)).const_mul
    (airyScale * airyPhase * airyOmega)).congr_deriv
  dsimp [airyV1]
  linear_combination airyScale * airyPhase * z * actualAi (airyOmega * z) * airyOmega_cube
lemma airyV2Prime_hasDerivAt (z : ℂ) : HasDerivAt airyV2Prime (z * airyV2 z) z := by
  apply ((actualAiPrime_ode z).const_mul (-airyScale)).congr_deriv
  dsimp [airyV2]
  ring

/-- The original Airy matrix satisfies its actual entire matrix ODE. -/
theorem actualAiryPhi0_hasDerivAt (z : ℂ) :
    HasDerivAt actualAiryPhi0 (actualAiryA z * actualAiryPhi0 z) z := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [actualAiryPhi0, actualAiryA, Matrix.mul_apply, Fin.sum_univ_two] using
      airyV1Prime_hasDerivAt z
  · simpa [actualAiryPhi0, actualAiryA, Matrix.mul_apply, Fin.sum_univ_two] using
      airyV2Prime_hasDerivAt z
  · simpa [actualAiryPhi0, actualAiryA, Matrix.mul_apply, Fin.sum_univ_two] using
    airyV1_hasDerivAt z
  · simpa [actualAiryPhi0, actualAiryA, Matrix.mul_apply, Fin.sum_univ_two] using
    airyV2_hasDerivAt z

theorem actualAiryPhi0_entire : AnalyticOnNhd ℂ actualAiryPhi0 univ :=
  (show Differentiable ℂ actualAiryPhi0 from fun z => (actualAiryPhi0_hasDerivAt
    z).differentiableAt)
    |>.differentiableOn.analyticOnNhd isOpen_univ

lemma actualAiryPhi0_det_hasDerivAt (z : ℂ) :
    HasDerivAt (fun w => Matrix.det (actualAiryPhi0 w)) 0 z := by
  have hd : HasDerivAt (fun w => airyV1Prime w * airyV2 w - airyV2Prime w * airyV1 w) 0 z := by
    apply (((airyV1Prime_hasDerivAt z).mul (airyV2_hasDerivAt z)).sub
      ((airyV2Prime_hasDerivAt z).mul (airyV1_hasDerivAt z))).congr_deriv
    ring
  simpa [actualAiryPhi0, Matrix.det_fin_two] using hd

lemma actualAi_initial_product : actualAi 0 * actualAiPrime 0 =
    -(1 / (2 * (Real.sqrt 3 : ℂ) * Real.pi)) := by
  have hpow : (3 : ℝ) ^ (2 / 3 : ℝ) * 3 ^ (1 / 3 : ℝ) = 3 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hs := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hden : ((3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3)) *
      (3 ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3)) = 2 * Real.sqrt 3 * Real.pi := by
    calc
      _ = ((3 : ℝ) ^ (2 / 3 : ℝ) * 3 ^ (1 / 3 : ℝ)) *
          (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) := by ring
      _ = 3 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) := by rw [hpow]
      _ = _ := by rw [airyGamma_reflection]; field_simp; nlinarith
  rw [actualAi_zero, actualAiPrime_zero]
  have hc : (((3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3) : ℝ) : ℂ) *
      ((3 ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3) : ℝ) : ℂ) =
      2 * (Real.sqrt 3 : ℂ) * Real.pi := by exact_mod_cast hden
  let A : ℂ := (Real.rpow 3 (2 / 3 : ℝ) : ℂ) * (Real.Gamma (2 / 3) : ℂ)
  let B : ℂ := (Real.rpow 3 (1 / 3 : ℝ) : ℂ) * (Real.Gamma (1 / 3) : ℂ)
  push_cast
  change (1 : ℂ) / (A : ℂ) * (-1 / (B : ℂ)) = _
  push_cast at hc
  change A * B = _ at hc
  rw [show (1 : ℂ) / (A : ℂ) * (-1 / (B : ℂ)) = -(1 / ((A : ℂ) * B)) by ring, hc]

lemma actualAiryPhi0_det_zero : Matrix.det (actualAiryPhi0 0) = -1 := by
  have he : Matrix.det (actualAiryPhi0 0) =
      airyScale ^ 2 * (airyPhase * (1 - airyOmega)) * (actualAi 0 * actualAiPrime 0) := by
    simp [actualAiryPhi0, Matrix.det_fin_two, airyV1, airyV2, airyV1Prime, airyV2Prime]
    ring
  rw [he, airyScale_sq, airyPhase_connection, actualAi_initial_product]
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp

theorem actualAiryPhi0_det (z : ℂ) : Matrix.det (actualAiryPhi0 z) = -1 := by
  have he := is_const_of_deriv_eq_zero
    (fun w => (actualAiryPhi0_det_hasDerivAt w).differentiableAt)
    (fun w => (actualAiryPhi0_det_hasDerivAt w).deriv) z 0
  exact he.trans actualAiryPhi0_det_zero

theorem actualAiryPhi0_inverse (z : ℂ) :
    actualAiryPhi0Inverse z * actualAiryPhi0 z = 1 ∧
      actualAiryPhi0 z * actualAiryPhi0Inverse z = 1 := by
  constructor
  · simp [actualAiryPhi0Inverse, neg_mul, Matrix.adjugate_mul, actualAiryPhi0_det]
  · simp [actualAiryPhi0Inverse, mul_neg, Matrix.mul_adjugate, actualAiryPhi0_det]

lemma airyMinusRay_eq_neg_omega : airyMinusRay = -airyOmega := by
  rw [airyMinusRay_explicit, airyOmega_explicit]
  ring

lemma airyOmega_rotate_plus : airyOmega * airyPlusRay = -1 := by
  simpa only [airyOmega, pow_succ] using airyPlusRay_cube
lemma airyOmega_rotate_minus : airyOmega * airyMinusRay = airyPlusRay := by
  rw [airyMinusRay_eq_neg_omega, airyOmega]
  linear_combination -airyPlusRay * airyPlusRay_cube
lemma airyOmega_sq_rotate_plus : airyOmega ^ 2 * airyPlusRay = airyMinusRay := by
  rw [pow_two, mul_assoc, airyOmega_rotate_plus, mul_neg_one, airyMinusRay_eq_neg_omega]
lemma airyOmega_sq_rotate_minus : airyOmega ^ 2 * airyMinusRay = -1 := by
  rw [pow_two, mul_assoc, airyOmega_rotate_minus, airyOmega_rotate_plus]

lemma airyMoment_rotate (α β z : ℂ) :
    β * airyMoment α 0 (β * z) = airyMoment (β * α) 0 z := by
  rw [airyMoment, airyMoment, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun r => by
    dsimp [airyMomentKernel]
    rw [show -(r : ℂ) ^ 3 / 3 - (β * z) * α * r =
      -(r : ℂ) ^ 3 / 3 - z * (β * α) * r by ring]
    ring)

lemma actualAi_weighted_rotate (β z : ℂ) : β * actualAi (β * z) =
    (airyMoment (β * airyPlusRay) 0 z - airyMoment (β * airyMinusRay) 0 z) /
      (2 * Real.pi * I) := by
  rw [actualAi, ← mul_div_assoc, mul_sub, airyMoment_rotate, airyMoment_rotate]

/-- The exact classical connection formula follows by cancellation of the same three ray
  integrals. -/
theorem actualAi_rotation (z : ℂ) : actualAi z + airyOmega * actualAi (airyOmega * z) +
    airyOmega ^ 2 * actualAi (airyOmega ^ 2 * z) = 0 := by
  rw [actualAi_weighted_rotate, actualAi_weighted_rotate, airyOmega_rotate_plus,
    airyOmega_rotate_minus, airyOmega_sq_rotate_plus, airyOmega_sq_rotate_minus, actualAi]
  ring

theorem actualAiPrime_rotation (z : ℂ) : actualAiPrime z +
    airyOmega ^ 2 * actualAiPrime (airyOmega * z) +
      airyOmega * actualAiPrime (airyOmega ^ 2 * z) = 0 := by
  have hd := ((actualAi_hasDerivAt z).add
    (((actualAi_hasDerivAt _).comp z ((hasDerivAt_id z).const_mul airyOmega)).const_mul
      airyOmega)).add
    (((actualAi_hasDerivAt _).comp z ((hasDerivAt_id z).const_mul (airyOmega ^ 2))).const_mul
      (airyOmega ^ 2))
  have he : (fun w : ℂ => actualAi w + airyOmega * actualAi (airyOmega * w) +
      airyOmega ^ 2 * actualAi (airyOmega ^ 2 * w)) = fun _ => 0 := funext actualAi_rotation
  change HasDerivAt (fun w : ℂ => actualAi w + airyOmega * actualAi (airyOmega * w) +
    airyOmega ^ 2 * actualAi (airyOmega ^ 2 * w)) _ z at hd
  rw [he] at hd
  have hh := hd.deriv
  rw [deriv_const] at hh
  dsimp only [id_eq] at hh
  linear_combination -hh - airyOmega * actualAiPrime (airyOmega ^ 2 * z) * airyOmega_cube

end WP.Analysis.ActualAiry
