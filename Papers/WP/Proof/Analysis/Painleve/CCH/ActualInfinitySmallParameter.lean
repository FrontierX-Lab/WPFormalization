import Papers.WP.Proof.Analysis.Painleve.CCH.ActualGlobalSchwarzUnivalence

/-! The actual Cardano phase gives a uniform small parameter already at the
fixed radius five. The three normalized roots retain their original labels. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveRadiusFive
open Complex Set Filter Metric MeasureTheory
open PainleveCardano PainleveNativeElliptic PainleveOriginalSchwarz
open PainleveSchwarzMiddle PainleveGlobalPeriods PainleveUnboundedSchwarz
open PainleveGlobalUnivalence PainleveNote9FullDomain
open scoped _root_.Topology

def infinitySmallParameter (s : ℂ) : ℂ := (infinityScale s)⁻¹ ^ 2

lemma infinityScale_im_pos {s : ℂ} (hs : 0 < s.im) : 0 < (infinityScale s).im := by
  rw [infinityScale_exp, exp_im]
  apply mul_pos (Real.exp_pos _)
  have hb := cardanoTheta_bounds hs
  have he : (log (cardanoQ s) / 3 + (Real.pi : ℂ) * I / 3).im =
      cardanoTheta s + Real.pi / 3 := by simp [cardanoTheta, Complex.log_im]
  rw [he]
  apply Real.sin_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_pos]

theorem infinitySmallParameter_im_neg {s : ℂ} (hs : 0 < s.im) :
    (infinitySmallParameter s).im < 0 := by
  have hr := infinityScale_re_pos hs
  have hi := infinityScale_im_pos hs
  have hn : 0 < normSq (infinityScale s) :=
    normSq_pos.mpr (infinityScale_ne_zero s)
  simp only [infinitySmallParameter, pow_two, mul_im, inv_im, inv_re]
  have hp : 0 < (infinityScale s).re / normSq (infinityScale s) := div_pos hr hn
  have hm : -(infinityScale s).im / normSq (infinityScale s) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos hi) hn
  nlinarith [mul_neg_of_pos_of_neg hp hm]

theorem infinityScale_norm_sq_gt_five {s : ℂ} (hs : 0 < s.im) (hfive : 5 ≤ ‖s‖) :
    5 < ‖infinityScale s‖ ^ 2 := by
  have hq := cardanoQ_infinity_growth hs
  rw [← infinityScale_norm_cube hs] at hq
  have hh : 12 ≤ ‖infinityScale s‖ ^ 3 := by linarith
  by_contra! hn
  have h0 := norm_nonneg (infinityScale s)
  have h6 : ‖infinityScale s‖ ^ 6 ≤ 125 := by
    calc _ = (‖infinityScale s‖ ^ 2) ^ 3 := by ring
         _ ≤ 5 ^ 3 := pow_le_pow_left₀ (sq_nonneg _) hn 3
         _ = 125 := by norm_num
  nlinarith [sq_nonneg (‖infinityScale s‖ ^ 3 - 12)]

theorem infinitySmallParameter_norm_lt {s : ℂ} (hs : 0 < s.im) (hfive : 5 ≤ ‖s‖) :
    ‖infinitySmallParameter s‖ < 1 / 5 := by
  have hh := infinityScale_norm_sq_gt_five hs hfive
  rw [infinitySmallParameter, norm_pow, norm_inv, inv_pow]
  have hp : 0 < ‖infinityScale s‖ ^ 2 := by linarith
  simpa only [one_div] using
    (inv_lt_inv₀ hp (by norm_num : (0 : ℝ) < 5)).mpr hh

def smallParameterRoots (q : ℂ) (k : Fin 3) : ℂ :=
  infinityRootConstant k + (infinityRootConstant k)⁻¹ * q

lemma actual_scaled_root_small_parameter (s : ℂ) (k : Fin 3) :
    cardanoRoot k s / infinityScale s =
      smallParameterRoots (infinitySmallParameter s) k - (infinityScale s)⁻¹ := by
  rw [scaledRoot_exact]
  unfold smallParameterRoots infinitySmallParameter
  ring

lemma smallParameterRoots_gap_error {q : ℂ} (i j : Fin 3) :
    ‖(smallParameterRoots q i - smallParameterRoots q j) -
      (infinityRootConstant i - infinityRootConstant j)‖ ≤ 2 * ‖q‖ := by
  have he : (smallParameterRoots q i - smallParameterRoots q j) -
      (infinityRootConstant i - infinityRootConstant j) =
      ((infinityRootConstant i)⁻¹ - (infinityRootConstant j)⁻¹) * q := by
    unfold smallParameterRoots
    ring
  rw [he, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖(infinityRootConstant i)⁻¹ - (infinityRootConstant j)⁻¹‖ ≤
      ‖(infinityRootConstant i)⁻¹‖ + ‖(infinityRootConstant j)⁻¹‖ := norm_sub_le _ _
    _ = 2 := by
      rw [norm_inv, norm_inv, infinityRootConstant_norm, infinityRootConstant_norm]
      norm_num

theorem smallParameterRoots_right_gaps {q : ℂ} (hq : ‖q‖ ≤ 1 / 5) :
    0 < (smallParameterRoots q 0 - smallParameterRoots q 2).re ∧
      0 < (smallParameterRoots q 1 - smallParameterRoots q 2).re := by
  have hA := (abs_le.mp (abs_re_le_norm
    ((smallParameterRoots q 0 - smallParameterRoots q 2) -
      (infinityRootConstant 0 - infinityRootConstant 2)))).1
  have hB := (abs_le.mp (abs_re_le_norm
    ((smallParameterRoots q 1 - smallParameterRoots q 2) -
      (infinityRootConstant 1 - infinityRootConstant 2)))).1
  have hA' := smallParameterRoots_gap_error (q := q) 0 2
  have hB' := smallParameterRoots_gap_error (q := q) 1 2
  simp only [sub_re, infinityTriple_gap_re.1, infinityTriple_gap_re.2] at hA hB
  simp only [sub_re]
  constructor <;> linarith

lemma normalizedJShape_translate (v : Fin 3 → ℂ) (c : ℂ) :
    normalizedJShape (fun k => v k - c) = normalizedJShape v := by
  simp only [normalizedJShape, sub_sub_sub_cancel_right]

lemma normalizedHatShape_translate (v : Fin 3 → ℂ) (c : ℂ) :
    normalizedHatShape (fun k => v k - c) = normalizedHatShape v := by
  simp only [normalizedHatShape, sub_sub_sub_cancel_right]

def smallParameterSchwarz (q : ℂ) : ℂ :=
  normalizedHatShape (smallParameterRoots q) / normalizedJShape (smallParameterRoots q)

/-- The exact parameter and all branch conditions are actually supplied at radius5. -/
theorem actualSchwarz_smallParameter {s : ℂ} (hs : 0 < s.im) (hfive : 5 ≤ ‖s‖) :
    globalOriginalSchwarz s = smallParameterSchwarz (infinitySmallParameter s) := by
  have hsmall := (infinitySmallParameter_norm_lt hs hfive).le
  have hg := smallParameterRoots_right_gaps hsmall
  have he : (fun k => cardanoRoot k s / infinityScale s) =
      fun k => smallParameterRoots (infinitySmallParameter s) k - (infinityScale s)⁻¹ :=
    funext (actual_scaled_root_small_parameter s)
  have hA : 0 < ((cardanoRoot 0 s - cardanoRoot 2 s) / infinityScale s).re := by
    rw [sub_div, actual_scaled_root_small_parameter s 0, actual_scaled_root_small_parameter s 2,
      sub_sub_sub_cancel_right]
    exact hg.1
  have hB : 0 < ((cardanoRoot 1 s - cardanoRoot 2 s) / infinityScale s).re := by
    rw [sub_div, actual_scaled_root_small_parameter s 1, actual_scaled_root_small_parameter s 2,
      sub_sub_sub_cancel_right]
    exact hg.2
  have hJ := normalized_actual_J hs hA
  have hH := normalized_actual_Hat hs hA hB
  rw [he, normalizedJShape_translate] at hJ
  rw [he, normalizedHatShape_translate] at hH
  rw [smallParameterSchwarz, ← hJ, ← hH, globalOriginalSchwarz]
  field_simp [infinityScale_ne_zero s, complex_sqrt_ne_zero (infinityScale_ne_zero s),
    globalOriginalJ_ne_zero hs]

end WP.Analysis.PainleveRadiusFive
