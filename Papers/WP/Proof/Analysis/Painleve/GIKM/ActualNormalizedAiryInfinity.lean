import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualNormalizedAiryJumps

/-! Whole off-ray normalization of the new actual F/R auxiliary models. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.ActualAiry
open Complex Set Filter Metric Matrix Bornology
open WP.Analysis.PainleveKapaevActual WP.Analysis.PainleveSpectralActual
open scoped Topology Matrix.Norms.Elementwise ComplexConjugate

def normalizedAiryFNorm (z : ℂ) : Mat2 := airyNormalizedMatrix (normalizedAiryF z) z

def normalizedAiryRNorm (z : ℂ) : Mat2 :=
  (1 / (Real.sqrt 2 : ℂ)) • airyQ *
    Matrix.diagonal ![z ^ (-1 / 4 : ℂ), z ^ (1 / 4 : ℂ)] * normalizedAiryR z *
      Matrix.diagonal ![exp (airySaddlePhase z), exp (-airySaddlePhase z)]

def normalizedAiryInfinity : Filter ℂ := cocompact ℂ ⊓ 𝓟 normalizedAiryDomain

lemma normalizedAiry_rotated_im (z : ℂ) :
    (airyOmega * z).im = (Real.sqrt 3 * z.re - z.im) / 2 ∧
    (airyOmega ^ 2 * z).im = -(Real.sqrt 3 * z.re + z.im) / 2 := by
  constructor
  · rw [airyOmega_explicit]
    norm_num [mul_im, mul_re]
    ring
  · rw [normalizedAiryOmegaSq_explicit]
    norm_num [mul_im, mul_re]
    ring

lemma normalizedAiry_arg_pos {z : ℂ} (hi : 0 < z.im) : 0 < arg z := by
  have hn := arg_nonneg_iff.mpr hi.le
  by_contra hh
  have he : arg z = 0 := by linarith
  have hz := (arg_eq_zero_iff.mp he).2
  linarith

lemma normalizedAiry_cone0_arg {z : ℂ} (hz : z ∈ airyCone 0) :
    -Real.pi < arg z ∧ arg z < -(2 * Real.pi / 3) := by
  change z.im < 0 ∧ Real.sqrt 3 * z.re - z.im < 0 at hz
  have ha := arg_neg_iff.mpr hz.1
  have hz0 : z ≠ 0 := by intro he; norm_num [he] at hz
  have hd := airyPlus_rotation_data hz0 (neg_pi_lt_arg z) (by linarith [Real.pi_pos])
  have hr : (airyOmega * z).im < 0 := by rw [normalizedAiry_rotated_im z |>.1]; linarith
  have hh := arg_neg_iff.mpr hr
  rw [hd.2.2.2] at hh
  exact ⟨neg_pi_lt_arg z, by linarith⟩

lemma normalizedAiry_cone1_arg {z : ℂ} (hz : z ∈ airyCone 1) :
    -(2 * Real.pi / 3) ≤ arg z ∧ arg z ≤ 0 := by
  change z.im < 0 ∧ 0 < Real.sqrt 3 * z.re - z.im at hz
  have ha := arg_neg_iff.mpr hz.1
  have hz0 : z ≠ 0 := by intro he; norm_num [he] at hz
  have hd := airyPlus_rotation_data hz0 (neg_pi_lt_arg z) (by linarith [Real.pi_pos])
  have hr : 0 ≤ (airyOmega * z).im := by rw [normalizedAiry_rotated_im z |>.1]; linarith
  have hh := arg_nonneg_iff.mpr hr
  rw [hd.2.2.2] at hh
  exact ⟨by linarith, ha.le⟩

lemma normalizedAiry_cone2_arg {z : ℂ} (hz : z ∈ airyCone 2) :
    0 ≤ arg z ∧ arg z ≤ 2 * Real.pi / 3 := by
  change 0 < z.im ∧ 0 < Real.sqrt 3 * z.re + z.im at hz
  have ha := arg_nonneg_iff.mpr hz.1.le
  have hp : arg z < Real.pi := arg_lt_pi_iff.mpr (Or.inr hz.1.ne')
  have hz0 : z ≠ 0 := by intro he; norm_num [he] at hz
  have hd := airyMinus_rotation_data hz0 (by linarith [Real.pi_pos]) hp
  have hr : (airyOmega ^ 2 * z).im < 0 := by rw [normalizedAiry_rotated_im z |>.2]; linarith
  have hh := arg_neg_iff.mpr hr
  rw [hd.2.2.2] at hh
  exact ⟨ha, by linarith⟩

lemma normalizedAiry_cone3_arg {z : ℂ} (hz : z ∈ airyCone 3) :
    2 * Real.pi / 3 < arg z ∧ arg z < Real.pi := by
  change 0 < z.im ∧ Real.sqrt 3 * z.re + z.im < 0 at hz
  have ha := arg_nonneg_iff.mpr hz.1.le
  have hp : arg z < Real.pi := arg_lt_pi_iff.mpr (Or.inr hz.1.ne')
  have hz0 : z ≠ 0 := by intro he; norm_num [he] at hz
  have hd := airyMinus_rotation_data hz0 (by linarith [Real.pi_pos]) hp
  have hr : 0 < (airyOmega ^ 2 * z).im := by rw [normalizedAiry_rotated_im z |>.2]; linarith
  have hh := normalizedAiry_arg_pos hr
  rw [hd.2.2.2] at hh
  exact ⟨by linarith, hp⟩

/-- Two individually valid principal rotations prove the new +4pi/3 wrap. -/
lemma normalizedAiry_lower_branch {z : ℂ} (hz : z ∈ airyCone 0) :
    (airyOmega ^ 2 * z) ^ (1 / 4 : ℂ) = -airyOmega ^ 2 * z ^ (1 / 4 : ℂ) ∧
    airySaddlePhase (airyOmega ^ 2 * z) = airySaddlePhase z ∧
    (airyOmega ^ 2 * z) ^ (-3 / 2 : ℂ) = z ^ (-3 / 2 : ℂ) ∧
    arg (airyOmega ^ 2 * z) = arg z + 4 * Real.pi / 3 := by
  have ha := normalizedAiry_cone0_arg hz
  have hz0 : z ≠ 0 := by intro he; norm_num [he, airyCone] at hz
  have h0 := airyPlus_rotation_data hz0 ha.1 (by linarith [Real.pi_pos])
  have h1 := airyPlus_rotation_data (mul_ne_zero airyOmega_ne_zero hz0)
    (neg_pi_lt_arg _) (by rw [h0.2.2.2]; linarith [Real.pi_pos])
  have he : airyOmega * (airyOmega * z) = airyOmega ^ 2 * z := by ring
  rw [he] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1.1, h0.1, airyPhase_as_omega]
    ring_nf
    rw [I_sq]
    ring
  · rw [h1.2.1, h0.2.1]
    simp
  · rw [h1.2.2.1, h0.2.2.1]
    simp
  · rw [h1.2.2.2, h0.2.2.2]
    ring

/-- Two valid -2pi/3 steps prove the genuine upper-right -4pi/3 wrap. -/
lemma normalizedAiry_upper_branch {z : ℂ} (hz : z ∈ airyCone 3) :
    (airyOmega * z) ^ (1 / 4 : ℂ) = -airyOmega * z ^ (1 / 4 : ℂ) ∧
    airySaddlePhase (airyOmega * z) = airySaddlePhase z ∧
    (airyOmega * z) ^ (-3 / 2 : ℂ) = z ^ (-3 / 2 : ℂ) ∧
    arg (airyOmega * z) = arg z - 4 * Real.pi / 3 := by
  have ha := normalizedAiry_cone3_arg hz
  have hz0 : z ≠ 0 := by intro he; norm_num [he, airyCone] at hz
  have h0 := airyMinus_rotation_data hz0 (by linarith [Real.pi_pos]) ha.2
  have h1 := airyMinus_rotation_data (mul_ne_zero (pow_ne_zero 2 airyOmega_ne_zero) hz0)
    (by rw [h0.2.2.2]; linarith [Real.pi_pos]) (by rw [h0.2.2.2]; linarith [Real.pi_pos])
  have h4 : airyOmega ^ 4 = airyOmega := by
    rw [show 4 = 3 + 1 by norm_num, pow_succ, airyOmega_cube, one_mul]
  have he : airyOmega ^ 2 * (airyOmega ^ 2 * z) = airyOmega * z := by
    calc
      _ = airyOmega ^ 4 * z := by ring
      _ = _ := by rw [h4]
  rw [he] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1.1, h0.1, airyPhase_inv_as_omega]
    ring_nf
    rw [I_sq, h4]
    ring
  · rw [h1.2.1, h0.2.1]
    simp
  · rw [h1.2.2.1, h0.2.2.1]
    simp
  · rw [h1.2.2.2, h0.2.2.2]
    ring

lemma normalizedAiry_lower_diagonal {z r : ℂ} (hz : z ≠ 0)
    (hq : r ^ (1 / 4 : ℂ) = -airyOmega ^ 2 * z ^ (1 / 4 : ℂ)) :
    Matrix.diagonal ![z ^ (-1 / 4 : ℂ), z ^ (1 / 4 : ℂ)] * normalizedAiryLowerRotation =
      Matrix.diagonal ![r ^ (-1 / 4 : ℂ), r ^ (1 / 4 : ℂ)] := by
  have hzq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz)
  ext i j
  fin_cases i <;> fin_cases j
  · norm_num [normalizedAiryLowerRotation, Matrix.mul_apply, Fin.sum_univ_two]
    rw [cpow_neg, cpow_neg, hq]
    field_simp [hzq, airyOmega_ne_zero]
    ring_nf
    rw [airyOmega_cube]
  · simp [normalizedAiryLowerRotation, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [normalizedAiryLowerRotation, Matrix.mul_apply, Fin.sum_univ_two]
  · norm_num [normalizedAiryLowerRotation, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hq]
    ring

lemma normalizedAiry_upper_diagonal {z r : ℂ} (hz : z ≠ 0)
    (hq : r ^ (1 / 4 : ℂ) = -airyOmega * z ^ (1 / 4 : ℂ)) :
    Matrix.diagonal ![z ^ (-1 / 4 : ℂ), z ^ (1 / 4 : ℂ)] * normalizedAiryUpperRotation =
      Matrix.diagonal ![r ^ (-1 / 4 : ℂ), r ^ (1 / 4 : ℂ)] := by
  have hzq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz)
  ext i j
  fin_cases i <;> fin_cases j
  · norm_num [normalizedAiryUpperRotation, Matrix.mul_apply, Fin.sum_univ_two]
    rw [cpow_neg, cpow_neg, hq]
    field_simp [hzq, airyOmega_ne_zero]
    ring_nf
    rw [airyOmega_cube]
  · simp [normalizedAiryUpperRotation, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [normalizedAiryUpperRotation, Matrix.mul_apply, Fin.sum_univ_two]
  · norm_num [normalizedAiryUpperRotation, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hq]
    ring

lemma normalizedAiry_left_transport (H M : Mat2) (z r : ℂ)
    (hD : Matrix.diagonal ![z ^ (-1 / 4 : ℂ), z ^ (1 / 4 : ℂ)] * H =
      Matrix.diagonal ![r ^ (-1 / 4 : ℂ), r ^ (1 / 4 : ℂ)])
    (hp : airySaddlePhase r = airySaddlePhase z) :
    airyNormalizedMatrix (H * M) z = airyNormalizedMatrix M r := by
  let Q0 : Mat2 := (1 / (Real.sqrt 2 : ℂ)) • airyQ
  let D0 : Mat2 := Matrix.diagonal ![z ^ (-1 / 4 : ℂ), z ^ (1 / 4 : ℂ)]
  let D1 : Mat2 := Matrix.diagonal ![r ^ (-1 / 4 : ℂ), r ^ (1 / 4 : ℂ)]
  change D0 * H = D1 at hD
  change (Q0 * D0) * (H * M) *
      Matrix.diagonal ![exp (-airySaddlePhase z), exp (airySaddlePhase z)] =
    (Q0 * D1) * M * Matrix.diagonal ![exp (-airySaddlePhase r), exp (airySaddlePhase r)]
  rw [hp, ← mul_assoc (Q0 * D0) H M, mul_assoc Q0 D0 H, hD]

lemma normalizedAiry_lower_normalization {z : ℂ} (hz : z ∈ airyCone 0) :
    airyNormalizedMatrix (normalizedAiryExtension 0 z) z =
      airyNormalizedFrame 1 (airyOmega ^ 2 * z) := by
  have hz0 : z ≠ 0 := by intro he; norm_num [he, airyCone] at hz
  have hd := normalizedAiry_lower_branch hz
  rw [normalizedAiry_lower_rotation]
  exact normalizedAiry_left_transport _ _ _ _ (normalizedAiry_lower_diagonal hz0 hd.1) hd.2.1

lemma normalizedAiry_upper_normalization {z : ℂ} (hz : z ∈ airyCone 3) :
    airyNormalizedMatrix (normalizedAiryExtension 3 z) z =
      airyNormalizedFrame 0 (airyOmega * z) := by
  have hz0 : z ≠ 0 := by intro he; norm_num [he, airyCone] at hz
  have hd := normalizedAiry_upper_branch hz
  rw [normalizedAiry_upper_rotation]
  have hm : actualAirySectorFrame 0 (airyOmega * z) = actualAiryPhi0 (airyOmega * z) := by
    simp [actualAirySectorFrame, airySectorConstant]
  change airyNormalizedMatrix _ z = airyNormalizedMatrix _ _
  rw [hm]
  exact normalizedAiry_left_transport _ _ _ _ (normalizedAiry_upper_diagonal hz0 hd.1) hd.2.1

/-- One genuine constant covers ALL off-ray points, including arbitrarily near every ray. -/
theorem normalizedAiryF_uniform_first_correction {z : ℂ} (hz : z ∈ normalizedAiryDomain)
    (hn : 1 ≤ ‖z‖) :
    ‖normalizedAiryFNorm z - (1 + z ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient)‖ ≤
      airySectorErrorConstant (Real.pi / 3) * ‖z‖ ^ (-3 : ℝ) := by
  have hδ : 0 < Real.pi / 3 := by linarith [Real.pi_pos]
  have hδw : Real.pi / 3 < 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  obtain ⟨j, hj⟩ := (normalizedAiryDomain_iff z).mp hz
  rw [normalizedAiryFNorm, normalizedAiryF_on_cone j hj]
  fin_cases j
  · change ‖airyNormalizedMatrix (normalizedAiryExtension 0 z) z - _‖ ≤ _
    have ha := normalizedAiry_cone0_arg hj
    have hd := normalizedAiry_lower_branch hj
    have hnorm : ‖airyOmega ^ 2 * z‖ = ‖z‖ := by
      rw [norm_mul, norm_pow, airyOmega_norm, one_pow, one_mul]
    rw [normalizedAiry_lower_normalization hj]
    have hh := actualAiryPhi1_uniform_first_correction hδ hδw
      (by simpa only [hnorm] using hn : 1 ≤ ‖airyOmega ^ 2 * z‖)
      (by rw [hd.2.2.2]; linarith [Real.pi_pos])
      (by rw [hd.2.2.2]; linarith [Real.pi_pos])
    simpa only [hd.2.2.1, hnorm] using hh
  · change ‖airyNormalizedMatrix (normalizedAiryExtension 1 z) z - _‖ ≤ _
    have ha := normalizedAiry_cone1_arg hj
    rw [(normalizedAiryExtension_matches z).1]
    have hh := actualAiryPhi0_uniform_first_correction hδ hδw hn
      (by linarith) (by linarith)
    simpa [airyNormalizedFrame, actualAirySectorFrame, airySectorConstant] using hh
  · change ‖airyNormalizedMatrix (normalizedAiryExtension 2 z) z - _‖ ≤ _
    have ha := normalizedAiry_cone2_arg hj
    rw [(normalizedAiryExtension_matches z).2.1]
    exact actualAiryPhi1_uniform_first_correction hδ hδw hn (by linarith) (by linarith)
  · change ‖airyNormalizedMatrix (normalizedAiryExtension 3 z) z - _‖ ≤ _
    have ha := normalizedAiry_cone3_arg hj
    have hd := normalizedAiry_upper_branch hj
    have hnorm : ‖airyOmega * z‖ = ‖z‖ := by rw [norm_mul, airyOmega_norm, one_mul]
    rw [normalizedAiry_upper_normalization hj]
    have hh := actualAiryPhi0_uniform_first_correction hδ hδw
      (by simpa only [hnorm] using hn : 1 ≤ ‖airyOmega * z‖)
      (by rw [hd.2.2.2]; linarith [Real.pi_pos])
      (by rw [hd.2.2.2]; linarith [Real.pi_pos])
    simpa only [hd.2.2.1, hnorm] using hh

lemma normalizedAiryRNorm_conjugate (z : ℂ) :
    normalizedAiryRNorm z =
      normalizedAirySigma1 * normalizedAiryFNorm z * normalizedAirySigma1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normalizedAiryRNorm, normalizedAiryFNorm, normalizedAiryR,
      airyNormalizedMatrix, normalizedAirySigma1, normalizedAirySigma3, airyQ,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, Matrix.mulVec, dotProduct,
      Matrix.diagonal_apply] <;> ring

lemma normalizedAiryPermutation_norm_le (M : Mat2) :
    ‖normalizedAirySigma1 * M * normalizedAirySigma1‖ ≤ ‖M‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg M)).mpr
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normalizedAirySigma1, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul, Matrix.mulVec, dotProduct]
  all_goals exact Matrix.norm_entry_le_entrywise_sup_norm M

lemma normalizedAiryPermutation_squared (M : Mat2) :
    normalizedAirySigma1 * (normalizedAirySigma1 * M * normalizedAirySigma1) *
      normalizedAirySigma1 = M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normalizedAirySigma1, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul, Matrix.mulVec, dotProduct]

lemma normalizedAiryPermutation_norm (M : Mat2) :
    ‖normalizedAirySigma1 * M * normalizedAirySigma1‖ = ‖M‖ := by
  apply le_antisymm (normalizedAiryPermutation_norm_le M)
  have hh := normalizedAiryPermutation_norm_le (normalizedAirySigma1 * M * normalizedAirySigma1)
  rwa [normalizedAiryPermutation_squared] at hh

lemma normalizedAiryPermutation_first_error (M : Mat2) (p : ℂ) :
    normalizedAirySigma1 * (M - (1 + p • airyFirstMatrixCoefficient)) * normalizedAirySigma1 =
      normalizedAirySigma1 * M * normalizedAirySigma1 - (1 - p • airyFirstMatrixCoefficient) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normalizedAirySigma1, airyFirstMatrixCoefficient, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMul, Matrix.mulVec, dotProduct]
  all_goals ring

/-- The SAME concrete new R has the opposite phase and first matrix coefficient. -/
theorem normalizedAiryR_uniform_first_correction {z : ℂ} (hz : z ∈ normalizedAiryDomain)
    (hn : 1 ≤ ‖z‖) :
    ‖normalizedAiryRNorm z - (1 - z ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient)‖ ≤
      airySectorErrorConstant (Real.pi / 3) * ‖z‖ ^ (-3 : ℝ) := by
  rw [normalizedAiryRNorm_conjugate, ← normalizedAiryPermutation_first_error,
    normalizedAiryPermutation_norm]
  exact normalizedAiryF_uniform_first_correction hz hn

lemma normalizedAiryPermutation_coefficient :
    normalizedAirySigma1 * airyFirstMatrixCoefficient * normalizedAirySigma1 =
      -airyFirstMatrixCoefficient := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normalizedAirySigma1, airyFirstMatrixCoefficient, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMul, Matrix.mulVec, dotProduct]

/-- An actual path in the complement of ALL four closed rays. -/
theorem normalizedAiry_it_tendsto :
    Tendsto (fun t : ℝ => (t : ℂ) * I) atTop normalizedAiryInfinity := by
  apply tendsto_inf.mpr
  constructor
  · rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have hh : (fun t : ℝ => ‖(t : ℂ) * I‖) =ᶠ[atTop] id := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simp only [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht, id_eq]
    exact tendsto_congr' hh |>.mpr tendsto_id
  · apply tendsto_principal.mpr
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    apply (normalizedAiryDomain_iff _).mpr
    refine ⟨2, ?_⟩
    change 0 < ((t : ℂ) * I).im ∧ 0 < Real.sqrt 3 * ((t : ℂ) * I).re + ((t : ℂ) * I).im
    simpa only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
      sub_zero, mul_one, add_zero, zero_add] using And.intro ht ht

/-- Full off-ray infinity is genuinely non-vacuous; no separation or empty cone is used. -/
theorem normalizedAiryInfinity_neBot : NeBot normalizedAiryInfinity :=
  normalizedAiry_it_tendsto.neBot

lemma normalizedAiry_norm_atTop :
    Tendsto (fun z : ℂ => ‖z‖) normalizedAiryInfinity atTop :=
  (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left

lemma normalizedAiry_power_tendsto :
    Tendsto (fun z : ℂ => z ^ (-3 / 2 : ℂ)) normalizedAiryInfinity (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
    normalizedAiry_norm_atTop
  convert! hh using 1
  funext z
  convert! Complex.norm_cpow_real z (-3 / 2 : ℝ) using 1 <;> norm_num

lemma normalizedAiryF_error_tendsto :
    Tendsto (fun z : ℂ => normalizedAiryFNorm z -
      (1 + z ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient)) normalizedAiryInfinity (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim : Tendsto (fun z : ℂ =>
      airySectorErrorConstant (Real.pi / 3) * ‖z‖ ^ (-3 : ℝ)) normalizedAiryInfinity (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp
        normalizedAiry_norm_atTop).const_mul (airySectorErrorConstant (Real.pi / 3))
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  have hm : ∀ᶠ z in normalizedAiryInfinity, z ∈ normalizedAiryDomain :=
    (show ∀ᶠ z in 𝓟 normalizedAiryDomain, z ∈ normalizedAiryDomain by simp)
      |>.filter_mono inf_le_right
  filter_upwards [hm, normalizedAiry_norm_atTop.eventually_ge_atTop 1] with z hz hn
  exact normalizedAiryF_uniform_first_correction hz hn

/-- Whole off-ray normalization of the SAME new F, with genuine NeBot above. -/
theorem normalizedAiryF_full_tendsto :
    Tendsto normalizedAiryFNorm normalizedAiryInfinity (𝓝 1) := by
  have hb : Tendsto (fun z : ℂ => (1 : Mat2) + z ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient)
      normalizedAiryInfinity (𝓝 1) := by
    simpa only [zero_smul, add_zero] using
      tendsto_const_nhds.add (normalizedAiry_power_tendsto.smul_const airyFirstMatrixCoefficient)
  have hh := normalizedAiryF_error_tendsto.add hb
  convert! hh using 1
  · funext z
    abel
  · simp

/-- Whole off-ray normalization of R with phase -zeta, rather than the old incompatible claim. -/
theorem normalizedAiryR_full_tendsto :
    Tendsto normalizedAiryRNorm normalizedAiryInfinity (𝓝 1) := by
  have hh := (normalizedAiryF_full_tendsto.const_mul normalizedAirySigma1).mul_const
    normalizedAirySigma1
  simpa only [← normalizedAiryRNorm_conjugate, mul_one, normalizedAirySigma1_squared] using hh

end WP.Analysis.ActualAiry
