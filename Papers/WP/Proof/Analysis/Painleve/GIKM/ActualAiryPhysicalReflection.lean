import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualNormalizedAiryJumps
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The original Airy ray integrals and sector frames obey their literal real reflection. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.ActualAiry

open Complex Matrix MeasureTheory Set
open scoped ComplexConjugate

private theorem airyMoment_conj (α : ℂ) (n : ℕ) (z : ℂ) :
    conj (airyMoment α n z) = airyMoment (conj α) n (conj z) := by
  unfold airyMoment
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with r
  simp only [airyMomentKernel, map_mul, map_neg, map_pow, map_div₀, map_sub, map_ofNat, conj_ofReal,
    ← exp_conj]

private theorem airyRay_conj : conj airyPlusRay = airyMinusRay ∧ conj airyMinusRay = airyPlusRay := by
  have h : conj airyPlusRay = airyMinusRay := by
    simp only [airyPlusRay, airyMinusRay, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, neg_mul]
  exact ⟨h, by rw [← h, conj_conj]⟩

private theorem airyMomentDifference_conj (n : ℕ) (z : ℂ) :
    conj ((airyMoment airyPlusRay n (conj z) - airyMoment airyMinusRay n (conj z)) /
      (2 * Real.pi * I)) =
      (airyMoment airyPlusRay n z - airyMoment airyMinusRay n z) / (2 * Real.pi * I) := by
  simp only [map_div₀, map_sub, airyMoment_conj, airyRay_conj.1, airyRay_conj.2, conj_conj,
    map_mul, map_ofNat, conj_ofReal, conj_I, mul_neg, div_neg]
  ring

theorem actualAi_conj (z : ℂ) : conj (actualAi (conj z)) = actualAi z :=
  airyMomentDifference_conj 0 z

theorem actualAiPrime_conj (z : ℂ) : conj (actualAiPrime (conj z)) = actualAiPrime z :=
  airyMomentDifference_conj 1 z

private theorem airyOmega_conj : conj airyOmega = airyOmega ^ 2 := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [airyOmega_explicit]
  simp only [map_add, map_mul, map_neg, map_div₀, map_one, map_ofNat, conj_ofReal, conj_I]
  ring_nf
  rw [hs, Complex.I_sq]
  ring

private theorem airyPhase_conj_products :
    conj airyPhase * airyOmega = I ∧
      conj airyPhase * airyOmega ^ 2 = -airyPhase ∧
      airyPhase * airyOmega = -conj airyPhase := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  constructor
  · rw [airyPhase_explicit, airyOmega_explicit]
    simp only [map_add, map_div₀, map_ofNat, conj_ofReal, conj_I]
    linear_combination (I / 4) * hs - (1 / 4 : ℂ) * (Real.sqrt 3 : ℂ) * Complex.I_sq
  · constructor
    · have h₁ : conj airyPhase * airyOmega = I := by
        rw [airyPhase_explicit, airyOmega_explicit]
        simp only [map_add, map_div₀, map_ofNat, conj_ofReal, conj_I]
        linear_combination (I / 4) * hs - (1 / 4 : ℂ) * (Real.sqrt 3 : ℂ) * Complex.I_sq
      rw [pow_two, ← mul_assoc, h₁, airyOmega_explicit, airyPhase_explicit]
      linear_combination (Real.sqrt 3 : ℂ) / 2 * Complex.I_sq
    · rw [airyPhase_explicit, airyOmega_explicit]
      simp only [map_add, map_div₀, map_ofNat, conj_ofReal, conj_I]
      linear_combination (I / 4) * hs + (1 / 4 : ℂ) * (Real.sqrt 3 : ℂ) * Complex.I_sq

private theorem airyV1_conj (z : ℂ) : conj (airyV1 (conj z)) = airyV1 z + I * airyV2 z := by
  obtain ⟨h₁, h₂, _⟩ := airyPhase_conj_products
  have hv : actualAi (airyOmega ^ 2 * z) =
      -airyOmega * actualAi z - airyOmega ^ 2 * actualAi (airyOmega * z) := by
    linear_combination airyOmega * actualAi_rotation z -
      actualAi (airyOmega ^ 2 * z) * airyOmega_cube
  have hTerm : conj (actualAi (airyOmega * conj z)) = actualAi (airyOmega ^ 2 * z) := by
    rw [show airyOmega * conj z = conj (airyOmega ^ 2 * z) by
      rw [← airyOmega_conj, map_mul, conj_conj], actualAi_conj]
  unfold airyV1 airyV2 airyScale
  simp only [map_mul, conj_ofReal, hTerm, hv]
  calc
    _ = (Real.sqrt (2 * Real.pi) : ℂ) *
        (-(conj airyPhase * airyOmega) * actualAi z -
          (conj airyPhase * airyOmega ^ 2) * actualAi (airyOmega * z)) := by ring
    _ = _ := by rw [h₁, h₂]; ring

private theorem airyV1Prime_conj (z : ℂ) :
    conj (airyV1Prime (conj z)) = airyV1Prime z + I * airyV2Prime z := by
  obtain ⟨h₁, _, h₃⟩ := airyPhase_conj_products
  have hv : actualAiPrime (airyOmega ^ 2 * z) =
      -airyOmega ^ 2 * actualAiPrime z - airyOmega * actualAiPrime (airyOmega * z) := by
    linear_combination airyOmega ^ 2 * actualAiPrime_rotation z -
      (actualAiPrime (airyOmega ^ 2 * z) + airyOmega * actualAiPrime (airyOmega * z)) * airyOmega_cube
  have hTerm : conj (actualAiPrime (airyOmega * conj z)) = actualAiPrime (airyOmega ^ 2 * z) := by
    rw [show airyOmega * conj z = conj (airyOmega ^ 2 * z) by
      rw [← airyOmega_conj, map_mul, conj_conj], actualAiPrime_conj]
  unfold airyV1Prime airyV2Prime airyScale
  simp only [map_mul, conj_ofReal, hTerm, airyOmega_conj, hv]
  calc
    _ = (Real.sqrt (2 * Real.pi) : ℂ) *
        (-(conj airyPhase * airyOmega) * airyOmega ^ 3 * actualAiPrime z -
          conj airyPhase * airyOmega ^ 3 * actualAiPrime (airyOmega * z)) := by ring
    _ = _ := by
      rw [airyOmega_cube, h₁]
      linear_combination -(Real.sqrt (2 * Real.pi) : ℂ) * actualAiPrime (airyOmega * z) * h₃

/-- The original two Airy columns reflect by the exact lower triangular Stokes matrix. -/
theorem actualAiryPhi0_conj (z : ℂ) :
    (actualAiryPhi0 (conj z)).map conj = actualAiryPhi0 z * airySMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualAiryPhi0, airySMinus, Matrix.mul_apply, Fin.sum_univ_two, airyV1Prime_conj,
      airyV1_conj, airyV2, airyV2Prime, airyScale, actualAiPrime_conj, actualAi_conj] <;> ring

/-- The matching Airy sectors are exchanged exactly, including their original matrix order. -/
theorem normalizedAiryRExtension_conj (j : Fin 4) (z : ℂ) :
    (normalizedAiryRExtension j.rev (conj z)).map conj = normalizedAiryRExtension j z := by
  have hConst : airySMinus * (normalizedAiryConstant j.rev).map conj = normalizedAiryConstant j := by
    fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
      simp [Fin.rev, normalizedAiryConstant, normalizedAirySPlusInv, airySMinus, airySPlus,
        Matrix.mul_apply, Fin.sum_univ_two, Complex.I_sq]
  have hS₃ : normalizedAirySigma3.map conj = normalizedAirySigma3 := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [normalizedAirySigma3]
  have hS₁ : normalizedAirySigma1.map conj = normalizedAirySigma1 := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [normalizedAirySigma1]
  rw [normalizedAiryRExtension, normalizedAiryRExtension, normalizedAiryExtension,
    normalizedAiryExtension]
  simp only [Matrix.map_mul (f := conj), hS₃, hS₁, actualAiryPhi0_conj, mul_assoc]
  rw [← mul_assoc airySMinus _ normalizedAirySigma1, hConst]

end WP.Analysis.ActualAiry
