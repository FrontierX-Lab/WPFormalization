import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualAiryUniformSectorExpansion

/-! SAME original frames on their genuine asymptotic angular domains.
The literal four-cone model is not asserted to satisfy the incompatible global infinity claim. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.ActualAiry
open Complex Set Filter Metric Matrix
open WP.Analysis.PainleveKapaevActual WP.Analysis.PainleveSpectralActual
open scoped Topology Matrix.Norms.Elementwise ComplexConjugate

def airyQ : Mat2 := !![1, 1; 1, -1]

def airyNormalizedMatrix (F : Mat2) (z : ℂ) : Mat2 :=
  (1 / (Real.sqrt 2 : ℂ)) • airyQ *
    Matrix.diagonal ![z ^ (-1 / 4 : ℂ), z ^ (1 / 4 : ℂ)] * F *
      Matrix.diagonal ![exp (-airySaddlePhase z), exp (airySaddlePhase z)]

def airyNormalizedFrame (j : Fin 4) (z : ℂ) : Mat2 :=
  airyNormalizedMatrix (actualAirySectorFrame j z) z

def airyFirstMatrixCoefficient : Mat2 := !![-1 / 48, 1 / 8; -1 / 8, 1 / 48]

def airyScalarPattern (z r : ℂ) : Mat2 :=
  !![(airyNormalizedAiPrime r + airyNormalizedAi r) / 2,
      (airyNormalizedAiPrime z - airyNormalizedAi z) / 2;
    (airyNormalizedAiPrime r - airyNormalizedAi r) / 2,
      (airyNormalizedAiPrime z + airyNormalizedAi z) / 2]

lemma airyOmega_norm : ‖airyOmega‖ = 1 := by
  rw [airyOmega_exp]
  exact norm_exp_ofReal_mul_I _

lemma airyOmega_ne_zero : airyOmega ≠ 0 := by
  intro he
  have hh := airyOmega_norm
  norm_num [he] at hh

lemma airyPhase_ne_zero : airyPhase ≠ 0 := exp_ne_zero _

lemma airyOmega_sq_eq_inv : airyOmega ^ 2 = airyOmega⁻¹ := by
  have hh : airyOmega ^ 2 * airyOmega = 1 := by simpa only [pow_succ] using airyOmega_cube
  calc
    _ = airyOmega ^ 2 * (airyOmega * airyOmega⁻¹) := by
      rw [mul_inv_cancel₀ airyOmega_ne_zero, mul_one]
    _ = airyOmega⁻¹ := by rw [← mul_assoc, hh, one_mul]

lemma airyOmega_sq_exp : airyOmega ^ 2 = exp ((-(2 * Real.pi / 3 : ℝ)) * I) := by
  rw [airyOmega_sq_eq_inv, airyOmega_exp, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma airyPhase_as_omega : airyPhase = -I * airyOmega := by
  rw [airyPhase_explicit, airyOmega_explicit]
  ring_nf
  rw [I_sq]
  ring

lemma airyPhase_inv_as_omega : airyPhase⁻¹ = I * airyOmega ^ 2 := by
  have hh : airyPhase * (I * airyOmega ^ 2) = 1 := by
    rw [airyPhase_as_omega]
    ring_nf
    rw [I_sq, airyOmega_cube]
    norm_num
  calc
    _ = airyPhase⁻¹ * (airyPhase * (I * airyOmega ^ 2)) := by rw [hh, mul_one]
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ airyPhase_ne_zero, one_mul]

lemma airyPhase_sq_omega : airyPhase ^ 2 * airyOmega = -1 := by
  rw [airyPhase_as_omega]
  ring_nf
  rw [I_sq, airyOmega_cube]
  norm_num

lemma airyPhase_inv_sq_omega_sq : (airyPhase⁻¹) ^ 2 * airyOmega ^ 2 = -1 := by
  have h6 : airyOmega ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, airyOmega_cube]
    norm_num
  rw [airyPhase_inv_as_omega]
  ring_nf
  rw [I_sq, h6]
  norm_num

lemma airyScale_factor : airyScale = (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
  unfold airyScale
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  rfl

lemma airyRotation_cpow (β : ℝ) {z : ℂ} (hz : z ≠ 0)
    (hβ : β ∈ Ioc (-Real.pi) Real.pi) (hβz : β + arg z ∈ Ioc (-Real.pi) Real.pi) (a : ℂ) :
    (exp ((β : ℂ) * I) * z) ^ a = exp ((β : ℂ) * I * a) * z ^ a := by
  have hl : log (exp ((β : ℂ) * I)) = (β : ℂ) * I := by
    apply log_exp
    · simpa only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
        mul_zero, add_zero] using hβ.1
    · simpa only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
        mul_zero, add_zero] using hβ.2
  have ha : arg (exp ((β : ℂ) * I)) = β := by
    have hh := congrArg Complex.im hl
    simpa only [log_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
      mul_zero, add_zero] using hh
  have hm : log (exp ((β : ℂ) * I) * z) = log (exp ((β : ℂ) * I)) + log z :=
    Complex.log_mul (exp_ne_zero _) hz (by rw [ha]; exact hβz)
  rw [cpow_def_of_ne_zero (mul_ne_zero (exp_ne_zero _) hz), hm, hl, add_mul, exp_add,
    cpow_def_of_ne_zero hz]

lemma actualAiryFrame_one_rotated (z : ℂ) : actualAirySectorFrame 1 z =
    !![airyScale * airyPhase⁻¹ * airyOmega ^ 2 * actualAiPrime (airyOmega ^ 2 * z),
        -airyScale * actualAiPrime z;
      airyScale * airyPhase⁻¹ * actualAi (airyOmega ^ 2 * z), -airyScale * actualAi z] := by
  have h4 : airyOmega ^ 4 = airyOmega := by rw [show 4 = 3 + 1 by norm_num, pow_succ,
    airyOmega_cube, one_mul]
  rw [airyPhase_inv_as_omega]
  ext i j
  fin_cases i <;> fin_cases j
  · norm_num [actualAirySectorFrame, airySectorConstant, Matrix.mul_apply,
      Fin.sum_univ_two, actualAiryPhi0, airySMinus, airyV1Prime, airyV2Prime,
      airyPhase_as_omega]
    ring_nf
    rw [h4]
    linear_combination -I * airyScale * actualAiPrime_rotation z
  · simp [actualAirySectorFrame, airySectorConstant, Matrix.mul_apply, Fin.sum_univ_two,
      actualAiryPhi0, airySMinus, airyV2Prime]
  · norm_num [actualAirySectorFrame, airySectorConstant, Matrix.mul_apply,
      Fin.sum_univ_two, actualAiryPhi0, airySMinus, airyV1, airyV2, airyPhase_as_omega]
    linear_combination -I * airyScale * actualAi_rotation z
  · simp [actualAirySectorFrame, airySectorConstant, Matrix.mul_apply, Fin.sum_univ_two,
      actualAiryPhi0, airySMinus, airyV2]

lemma airyNormalizedMatrix_rotation (α c z : ℂ) (hz : z ≠ 0) (hc0 : c ≠ 0)
    (hc : c ^ 2 * α = -1)
    (hquarter : (α * z) ^ (1 / 4 : ℂ) = c * z ^ (1 / 4 : ℂ))
    (hphase : airySaddlePhase (α * z) = -airySaddlePhase z) :
    airyNormalizedMatrix
      !![airyScale * c * α * actualAiPrime (α * z), -airyScale * actualAiPrime z;
        airyScale * c * actualAi (α * z), -airyScale * actualAi z] z =
      airyScalarPattern z (α * z) := by
  have hα : α = -1 / c ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 hc0)).mpr
    linear_combination hc
  have hzq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz)
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [airyNormalizedMatrix, airyQ, Matrix.mul_apply, Fin.sum_univ_two,
      airyScalarPattern, airyNormalizedAi, airyNormalizedAiPrime, Matrix.vecMul,
      Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    try simp only [cpow_neg, Complex.exp_neg]
    try simp_rw [hquarter]
    try simp_rw [hphase]
    try simp only [Complex.exp_neg]
    rw [airyScale_factor]
    try rw [hα]
    field_simp [hc0, hzq, hs2, exp_ne_zero]
  all_goals ring_nf

lemma airyExp_arg (β : ℝ) (hβ : β ∈ Ioc (-Real.pi) Real.pi) :
    arg (exp ((β : ℂ) * I)) = β := by
  have hl : log (exp ((β : ℂ) * I)) = (β : ℂ) * I := by
    apply log_exp
    · simpa only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
        mul_zero, add_zero] using hβ.1
    · simpa only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
        mul_zero, add_zero] using hβ.2
  have hh := congrArg Complex.im hl
  simpa only [log_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
    mul_zero, add_zero] using hh

lemma airyRotation_arg (β : ℝ) {z : ℂ} (hz : z ≠ 0)
    (hβ : β ∈ Ioc (-Real.pi) Real.pi) (hβz : β + arg z ∈ Ioc (-Real.pi) Real.pi) :
    arg (exp ((β : ℂ) * I) * z) = β + arg z := by
  have ha := airyExp_arg β hβ
  rw [Complex.arg_mul (exp_ne_zero _) hz (by rw [ha]; exact hβz), ha]

lemma airyExp_neg_pi : exp (-(Real.pi : ℂ) * I) = -1 := by
  rw [show -(Real.pi : ℂ) * I = -((Real.pi : ℂ) * I) by ring,
    Complex.exp_neg, exp_pi_mul_I]
  norm_num

lemma airyPlus_rotation_data {z : ℂ} (hz : z ≠ 0)
    (hlo : -Real.pi < arg z) (hhi : arg z < Real.pi / 3) :
    (airyOmega * z) ^ (1 / 4 : ℂ) = airyPhase * z ^ (1 / 4 : ℂ) ∧
    airySaddlePhase (airyOmega * z) = -airySaddlePhase z ∧
    (airyOmega * z) ^ (-3 / 2 : ℂ) = -z ^ (-3 / 2 : ℂ) ∧
    arg (airyOmega * z) = 2 * Real.pi / 3 + arg z := by
  have hβ : (2 * Real.pi / 3 : ℝ) ∈ Ioc (-Real.pi) Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  have hβz : 2 * Real.pi / 3 + arg z ∈ Ioc (-Real.pi) Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  have h0 := airyRotation_cpow (2 * Real.pi / 3) hz hβ hβz (1 / 4 : ℂ)
  have h1 := airyRotation_cpow (2 * Real.pi / 3) hz hβ hβz (3 / 2 : ℂ)
  have hm := airyRotation_cpow (2 * Real.pi / 3) hz hβ hβz (-3 / 2 : ℂ)
  have ha := airyRotation_arg (2 * Real.pi / 3) hz hβ hβz
  rw [← airyOmega_exp] at h0 h1 hm ha
  have hc0 : exp (((2 * Real.pi / 3 : ℝ) : ℂ) * I * (1 / 4 : ℂ)) = airyPhase := by
    unfold airyPhase
    congr 1
    push_cast
    ring
  have hc1 : exp (((2 * Real.pi / 3 : ℝ) : ℂ) * I * (3 / 2 : ℂ)) = -1 := by
    convert! exp_pi_mul_I using 1
    congr 1
    push_cast
    ring
  have hcm : exp (((2 * Real.pi / 3 : ℝ) : ℂ) * I * (-3 / 2 : ℂ)) = -1 := by
    convert! airyExp_neg_pi using 1
    congr 1
    push_cast
    ring
  rw [hc0] at h0
  rw [hc1] at h1
  rw [hcm] at hm
  refine ⟨h0, ?_, by simpa only [neg_one_mul] using hm, ha⟩
  unfold airySaddlePhase
  rw [h1]
  ring

lemma airyMinus_rotation_data {z : ℂ} (hz : z ≠ 0)
    (hlo : -Real.pi / 3 < arg z) (hhi : arg z < Real.pi) :
    (airyOmega ^ 2 * z) ^ (1 / 4 : ℂ) = airyPhase⁻¹ * z ^ (1 / 4 : ℂ) ∧
    airySaddlePhase (airyOmega ^ 2 * z) = -airySaddlePhase z ∧
    (airyOmega ^ 2 * z) ^ (-3 / 2 : ℂ) = -z ^ (-3 / 2 : ℂ) ∧
    arg (airyOmega ^ 2 * z) = -(2 * Real.pi / 3) + arg z := by
  have hβ : (-(2 * Real.pi / 3) : ℝ) ∈ Ioc (-Real.pi) Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  have hβz : -(2 * Real.pi / 3) + arg z ∈ Ioc (-Real.pi) Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  have h0 := airyRotation_cpow (-(2 * Real.pi / 3)) hz hβ hβz (1 / 4 : ℂ)
  have h1 := airyRotation_cpow (-(2 * Real.pi / 3)) hz hβ hβz (3 / 2 : ℂ)
  have hm := airyRotation_cpow (-(2 * Real.pi / 3)) hz hβ hβz (-3 / 2 : ℂ)
  have ha := airyRotation_arg (-(2 * Real.pi / 3)) hz hβ hβz
  have hrot : exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * I) = airyOmega ^ 2 := by
    simpa only [ofReal_neg] using airyOmega_sq_exp.symm
  rw [hrot] at h0 h1 hm ha
  have hc0 : exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * I * (1 / 4 : ℂ)) = airyPhase⁻¹ := by
    rw [airyPhase, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have hc1 : exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * I * (3 / 2 : ℂ)) = -1 := by
    convert! airyExp_neg_pi using 1
    congr 1
    push_cast
    ring
  have hcm : exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * I * (-3 / 2 : ℂ)) = -1 := by
    convert! exp_pi_mul_I using 1
    congr 1
    push_cast
    ring
  rw [hc0] at h0
  rw [hc1] at h1
  rw [hcm] at hm
  refine ⟨h0, ?_, by simpa only [neg_one_mul] using hm, ha⟩
  unfold airySaddlePhase
  rw [h1]
  ring

lemma airyNormalizedFrame_zero_eq {z : ℂ} (hz : z ≠ 0)
    (hlo : -Real.pi < arg z) (hhi : arg z < Real.pi / 3) :
    airyNormalizedFrame 0 z = airyScalarPattern z (airyOmega * z) := by
  have hd := airyPlus_rotation_data hz hlo hhi
  have hh := airyNormalizedMatrix_rotation airyOmega airyPhase z hz airyPhase_ne_zero
    airyPhase_sq_omega hd.1 hd.2.1
  simpa [airyNormalizedFrame, actualAirySectorFrame, airySectorConstant, actualAiryPhi0,
    airyV1, airyV2, airyV1Prime, airyV2Prime] using hh

lemma airyNormalizedFrame_one_eq {z : ℂ} (hz : z ≠ 0)
    (hlo : -Real.pi / 3 < arg z) (hhi : arg z < Real.pi) :
    airyNormalizedFrame 1 z = airyScalarPattern z (airyOmega ^ 2 * z) := by
  have hd := airyMinus_rotation_data hz hlo hhi
  rw [airyNormalizedFrame, actualAiryFrame_one_rotated]
  exact airyNormalizedMatrix_rotation (airyOmega ^ 2) airyPhase⁻¹ z hz
    (inv_ne_zero airyPhase_ne_zero) airyPhase_inv_sq_omega_sq hd.1 hd.2.1

lemma airy_half_sum_bound {u v : ℂ} {B : ℝ} (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ‖(u + v) / 2‖ ≤ B := by
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (norm_add_le u v).trans (by linarith)

lemma airy_half_sub_bound {u v : ℂ} {B : ℝ} (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ‖(u - v) / 2‖ ≤ B := by
  have hn : ‖-v‖ ≤ B := by simpa only [norm_neg] using hv
  simpa only [sub_eq_add_neg] using airy_half_sum_bound hu hn

lemma airyScalarPattern_first_bound {z r : ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hrp : r ^ (-3 / 2 : ℂ) = -z ^ (-3 / 2 : ℂ))
    (hzA : ‖airyNormalizedAi z - (1 - (5 / 48 : ℂ) * z ^ (-3 / 2 : ℂ))‖ ≤ B)
    (hzD : ‖airyNormalizedAiPrime z - (1 + (7 / 48 : ℂ) * z ^ (-3 / 2 : ℂ))‖ ≤ B)
    (hrA : ‖airyNormalizedAi r - (1 - (5 / 48 : ℂ) * r ^ (-3 / 2 : ℂ))‖ ≤ B)
    (hrD : ‖airyNormalizedAiPrime r - (1 + (7 / 48 : ℂ) * r ^ (-3 / 2 : ℂ))‖ ≤ B) :
    ‖airyScalarPattern z r - (1 + z ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient)‖ ≤ B := by
  rw [hrp] at hrA hrD
  apply (Matrix.norm_le_iff hB).mpr
  intro i j
  fin_cases i <;> fin_cases j
  · norm_num [airyScalarPattern, airyFirstMatrixCoefficient]
    convert! airy_half_sum_bound hrD hrA using 1
    congr 1
    ring
  · norm_num [airyScalarPattern, airyFirstMatrixCoefficient]
    convert! airy_half_sub_bound hzD hzA using 1
    congr 1
    ring
  · norm_num [airyScalarPattern, airyFirstMatrixCoefficient]
    convert! airy_half_sub_bound hrD hrA using 1
    congr 1
    ring
  · norm_num [airyScalarPattern, airyFirstMatrixCoefficient]
    convert! airy_half_sum_bound hzD hzA using 1
    congr 1
    ring

/-- Actual original PhiHat0, on its true closed angular window; original (2.30), N=1. -/
theorem actualAiryPhi0_uniform_first_correction {δ : ℝ} (hδ : 0 < δ)
    (hδw : δ < 2 * Real.pi / 3) {z : ℂ} (hz : 1 ≤ ‖z‖)
    (hlo : -Real.pi + δ ≤ arg z) (hhi : arg z ≤ Real.pi / 3 - δ) :
    ‖airyNormalizedFrame 0 z - (1 + z ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient)‖ ≤
      airySectorErrorConstant δ * ‖z‖ ^ (-3 : ℝ) := by
  have hz0 : z ≠ 0 := by intro he; norm_num [he] at hz
  have hδπ : δ < Real.pi := by linarith [Real.pi_pos]
  have ha : |arg z| ≤ Real.pi - δ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd := airyPlus_rotation_data hz0 (by linarith) (by linarith)
  have hnr : ‖airyOmega * z‖ = ‖z‖ := by rw [norm_mul, airyOmega_norm, one_mul]
  have har : |arg (airyOmega * z)| ≤ Real.pi - δ := by
    rw [hd.2.2.2]
    exact abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith⟩
  have hr := actualAi_uniform_first_correction hδ hδπ (by simpa only [hnr] using hz) har
  have h0 := actualAi_uniform_first_correction hδ hδπ hz ha
  rw [airyNormalizedFrame_zero_eq hz0 (by linarith) (by linarith)]
  apply airyScalarPattern_first_bound
    (mul_nonneg (airySectorErrorConstant_pos δ).le (Real.rpow_nonneg (norm_nonneg z) _))
    hd.2.2.1 h0.1 h0.2
  · simpa only [hnr] using hr.1
  · simpa only [hnr] using hr.2

/-- SAME original PhiHat1, only on its true closed angular window. This is not the
literal four-cone model's false global infinity assertion. -/
theorem actualAiryPhi1_uniform_first_correction {δ : ℝ} (hδ : 0 < δ)
    (hδw : δ < 2 * Real.pi / 3) {z : ℂ} (hz : 1 ≤ ‖z‖)
    (hlo : -Real.pi / 3 + δ ≤ arg z) (hhi : arg z ≤ Real.pi - δ) :
    ‖airyNormalizedFrame 1 z - (1 + z ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient)‖ ≤
      airySectorErrorConstant δ * ‖z‖ ^ (-3 : ℝ) := by
  have hz0 : z ≠ 0 := by intro he; norm_num [he] at hz
  have hδπ : δ < Real.pi := by linarith [Real.pi_pos]
  have ha : |arg z| ≤ Real.pi - δ := abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith⟩
  have hd := airyMinus_rotation_data hz0 (by linarith) (by linarith)
  have hnr : ‖airyOmega ^ 2 * z‖ = ‖z‖ := by
    rw [norm_mul, norm_pow, airyOmega_norm, one_pow, one_mul]
  have har : |arg (airyOmega ^ 2 * z)| ≤ Real.pi - δ := by
    rw [hd.2.2.2]
    exact abs_le.mpr ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hr := actualAi_uniform_first_correction hδ hδπ (by simpa only [hnr] using hz) har
  have h0 := actualAi_uniform_first_correction hδ hδπ hz ha
  rw [airyNormalizedFrame_one_eq hz0 (by linarith) (by linarith)]
  apply airyScalarPattern_first_bound
    (mul_nonneg (airySectorErrorConstant_pos δ).le (Real.rpow_nonneg (norm_nonneg z) _))
    hd.2.2.1 h0.1 h0.2
  · simpa only [hnr] using hr.1
  · simpa only [hnr] using hr.2

/-- Correct restriction of the SAME literal model to cone 0 AND the valid closed window.
No whole-four-cone infinity assertion is made. -/
theorem actualAiryModel_zero_valid_window {δ : ℝ} (hδ : 0 < δ)
    (hδw : δ < 2 * Real.pi / 3) {z : ℂ} (hz : 1 ≤ ‖z‖) (hcone : z ∈ airyCone 0)
    (hlo : -Real.pi + δ ≤ arg z) (hhi : arg z ≤ Real.pi / 3 - δ) :
    ‖airyNormalizedMatrix (actualAiryModel z) z -
      (1 + z ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient)‖ ≤
        airySectorErrorConstant δ * ‖z‖ ^ (-3 : ℝ) := by
  rw [actualAiryModel_on_cone 0 hcone]
  exact actualAiryPhi0_uniform_first_correction hδ hδw hz hlo hhi

/-- Correct restriction of the SAME literal model to cone 1 AND the valid closed window. -/
theorem actualAiryModel_one_valid_window {δ : ℝ} (hδ : 0 < δ)
    (hδw : δ < 2 * Real.pi / 3) {z : ℂ} (hz : 1 ≤ ‖z‖) (hcone : z ∈ airyCone 1)
    (hlo : -Real.pi / 3 + δ ≤ arg z) (hhi : arg z ≤ Real.pi - δ) :
    ‖airyNormalizedMatrix (actualAiryModel z) z -
      (1 + z ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient)‖ ≤
        airySectorErrorConstant δ * ‖z‖ ^ (-3 : ℝ) := by
  rw [actualAiryModel_on_cone 1 hcone]
  exact actualAiryPhi1_uniform_first_correction hδ hδw hz hlo hhi

end WP.Analysis.ActualAiry
