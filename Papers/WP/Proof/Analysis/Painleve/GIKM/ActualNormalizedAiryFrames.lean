import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualAiryFrameSectorMatching

/-! Concrete entire extensions of a new normalized Airy auxiliary model.
The frozen literal four-cone model is not redefined. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.ActualAiry
open Complex Set Filter Metric Matrix
open WP.Analysis.PainleveKapaevActual WP.Analysis.PainleveSpectralActual
open WP.Analysis.PainleveSpectralParameter
open scoped Topology Matrix.Norms.Elementwise ComplexConjugate

def normalizedAirySPlusInv : Mat2 := !![1, -I; 0, 1]

def normalizedAiryConstant (j : Fin 4) : Mat2 :=
  ![normalizedAirySPlusInv, 1, airySMinus, airySMinus * airySPlus] j

def normalizedAiryExtension (j : Fin 4) (z : ℂ) : Mat2 :=
  actualAiryPhi0 z * normalizedAiryConstant j

def normalizedAiryLowerRotation : Mat2 := Matrix.diagonal ![-airyOmega, -airyOmega ^ 2]
def normalizedAiryUpperRotation : Mat2 := Matrix.diagonal ![-airyOmega ^ 2, -airyOmega]

lemma normalizedAirySPlus_inverse :
    normalizedAirySPlusInv * airySPlus = 1 ∧ airySPlus * normalizedAirySPlusInv = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [normalizedAirySPlusInv, airySPlus, Matrix.mul_apply, Fin.sum_univ_two]

lemma normalizedAiryConstant_det (j : Fin 4) : Matrix.det (normalizedAiryConstant j) = 1 := by
  fin_cases j <;>
    simp [normalizedAiryConstant, normalizedAirySPlusInv, airySMinus, airySPlus,
      Matrix.det_fin_two]

lemma normalizedAiryExtension_hasDerivAt (j : Fin 4) (z : ℂ) :
    HasDerivAt (normalizedAiryExtension j) (actualAiryA z * normalizedAiryExtension j z) z := by
  apply (mat2_hasDerivAt_mul (actualAiryPhi0_hasDerivAt z)
    (hasDerivAt_const z (normalizedAiryConstant j))).congr_deriv
  simp only [normalizedAiryExtension, mul_zero, add_zero, mul_assoc]

lemma normalizedAiryExtension_entire (j : Fin 4) :
    AnalyticOnNhd ℂ (normalizedAiryExtension j) univ :=
  (show Differentiable ℂ (normalizedAiryExtension j) from fun z =>
    (normalizedAiryExtension_hasDerivAt j z).differentiableAt)
      |>.differentiableOn.analyticOnNhd isOpen_univ

lemma normalizedAiryExtension_det (j : Fin 4) (z : ℂ) :
    Matrix.det (normalizedAiryExtension j z) = -1 := by
  rw [normalizedAiryExtension, Matrix.det_mul, actualAiryPhi0_det,
    normalizedAiryConstant_det, mul_one]

lemma normalizedAiryExtension_matches (z : ℂ) :
    normalizedAiryExtension 1 z = actualAiryPhi0 z ∧
    normalizedAiryExtension 2 z = actualAirySectorFrame 1 z ∧
    normalizedAiryExtension 3 z = actualAirySectorFrame 2 z := by
  simp [normalizedAiryExtension, normalizedAiryConstant, actualAirySectorFrame,
    airySectorConstant]

lemma normalizedAiryExtension_inverse (j : Fin 4) (z : ℂ) :
    (-Matrix.adjugate (normalizedAiryExtension j z)) * normalizedAiryExtension j z = 1 ∧
      normalizedAiryExtension j z * (-Matrix.adjugate (normalizedAiryExtension j z)) = 1 := by
  constructor
  · simp [neg_mul, Matrix.adjugate_mul, normalizedAiryExtension_det]
  · simp [mul_neg, Matrix.mul_adjugate, normalizedAiryExtension_det]

lemma normalizedAiryMinus_explicit (z : ℂ) : normalizedAiryExtension 0 z =
    !![airyScale * airyPhase * airyOmega * actualAiPrime (airyOmega * z),
        airyScale * airyOmega * actualAiPrime (airyOmega ^ 2 * z);
      airyScale * airyPhase * actualAi (airyOmega * z),
        airyScale * airyOmega ^ 2 * actualAi (airyOmega ^ 2 * z)] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [normalizedAiryExtension, normalizedAiryConstant, normalizedAirySPlusInv,
      actualAiryPhi0, Matrix.mul_apply, Fin.sum_univ_two, airyV1Prime]
  · norm_num [normalizedAiryExtension, normalizedAiryConstant, normalizedAirySPlusInv,
      actualAiryPhi0, Matrix.mul_apply, Fin.sum_univ_two, airyV1Prime, airyV2Prime,
      airyPhase_as_omega]
    ring_nf
    rw [I_sq]
    linear_combination -airyScale * actualAiPrime_rotation z
  · simp [normalizedAiryExtension, normalizedAiryConstant, normalizedAirySPlusInv,
      actualAiryPhi0, Matrix.mul_apply, Fin.sum_univ_two, airyV1]
  · norm_num [normalizedAiryExtension, normalizedAiryConstant, normalizedAirySPlusInv,
      actualAiryPhi0, Matrix.mul_apply, Fin.sum_univ_two, airyV1, airyV2,
      airyPhase_as_omega]
    ring_nf
    rw [I_sq]
    linear_combination -airyScale * actualAi_rotation z

/-- An entire identity for the SAME actual Ai, with no branch premise. -/
theorem normalizedAiry_lower_rotation (z : ℂ) :
    normalizedAiryExtension 0 z =
      normalizedAiryLowerRotation * actualAirySectorFrame 1 (airyOmega ^ 2 * z) := by
  have harg : airyOmega ^ 2 * (airyOmega ^ 2 * z) = airyOmega * z := by
    have h4 : airyOmega ^ 4 = airyOmega := by
      rw [show 4 = 3 + 1 by norm_num, pow_succ, airyOmega_cube, one_mul]
    calc
      _ = airyOmega ^ 4 * z := by ring
      _ = _ := by rw [h4]
  rw [normalizedAiryMinus_explicit, actualAiryFrame_one_rotated, harg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normalizedAiryLowerRotation, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      airyPhase_inv_as_omega, airyPhase_as_omega]
  all_goals field_simp [airyOmega_ne_zero]

/-- The upper-right entire extension is exactly a rotated old PhiHat0. -/
theorem normalizedAiry_upper_rotation (z : ℂ) :
    normalizedAiryExtension 3 z =
      normalizedAiryUpperRotation * actualAiryPhi0 (airyOmega * z) := by
  rw [(normalizedAiryExtension_matches z).2.2, (actualAiryModel_jump_values z).2.1,
    actualAiryFrame_one_rotated]
  have harg : airyOmega * (airyOmega * z) = airyOmega ^ 2 * z := by ring
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [normalizedAiryUpperRotation, airySPlus, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, actualAiryPhi0,
      airyV1, airyV2, airyV1Prime, airyV2Prime, harg, airyPhase_inv_as_omega]
  · rw [airyPhase_as_omega]
    ring_nf
  · have h4 : airyOmega ^ 4 = airyOmega := by
      rw [show 4 = 3 + 1 by norm_num, pow_succ, airyOmega_cube, one_mul]
    ring_nf
    rw [I_sq, h4]
    linear_combination -airyScale * actualAiPrime_rotation z
  · rw [airyPhase_as_omega]
    ring_nf
  · ring_nf
    rw [I_sq]
    linear_combination -airyScale * actualAi_rotation z

end WP.Analysis.ActualAiry
