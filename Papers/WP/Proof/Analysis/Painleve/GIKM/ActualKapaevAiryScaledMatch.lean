import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPhysicalAirySmallness

/-! The matching error retains the deformation scale on the physical disk. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix ActualAiry PainleveKapaevActual PainleveInfinityActual
open scoped Matrix.Norms.Elementwise

private lemma norm_kapaevAiryCoordinate_rpow_lower {a : ℝ} (ha : 0 < a) {u : ℂ}
    (hu : ‖u‖ ≤ 5 * a / 2) :
    3 * a * ‖u‖ ^ (3 / 2 : ℝ) ≤ ‖kapaevAiryCoordinate a u‖ ^ (3 / 2 : ℝ) := by
  have hExp (x : ℝ) (hx : 0 ≤ x) : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
    rw [← Real.rpow_mul_natCast hx (3 / 2 : ℝ) 2,
      show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    (3 * a * ‖u‖ ^ (3 / 2 : ℝ)) ^ 2 = 9 * a ^ 2 * ‖u‖ ^ 3 := by
      rw [mul_pow, hExp _ (norm_nonneg _)]
      ring
    _ ≤ ‖kapaevAiryCoordinate a u‖ ^ 3 := norm_kapaevAiryCoordinate_cubed_lower ha hu
    _ = _ := (hExp _ (norm_nonneg _)).symm

private lemma norm_normalizedAiryRNorm_sub_one_le {z : ℂ} (hz : z ∈ normalizedAiryDomain)
    (hOne : 1 ≤ ‖z‖) :
    ‖normalizedAiryRNorm z - 1‖ ≤
      (airySectorErrorConstant (Real.pi / 3) + ‖airyFirstMatrixCoefficient‖) / ‖z‖ ^ (3 / 2 : ℝ) := by
  let A := z ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient
  have hY := zero_lt_one.trans_le hOne
  have hP : 0 < ‖z‖ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hY _
  have hR : ‖z‖ ^ (-3 : ℝ) ≤ (‖z‖ ^ (3 / 2 : ℝ))⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg _) (3 : ℝ)]
    exact inv_anti₀ hP (Real.rpow_le_rpow_of_exponent_le hOne (by norm_num))
  have hA : ‖A‖ = (‖z‖ ^ (3 / 2 : ℝ))⁻¹ * ‖airyFirstMatrixCoefficient‖ := by
    change ‖z ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient‖ = _
    have hExp : (-3 / 2 : ℂ) = ((-(3 / 2 : ℝ)) : ℂ) := by push_cast; ring
    have hExact : ‖z ^ (-(↑(3 / 2 : ℝ) : ℂ))‖ = ‖z‖ ^ (-(3 / 2 : ℝ)) := by
      simpa only [Complex.ofReal_neg] using Complex.norm_cpow_real z (-(3 / 2 : ℝ))
    have hNorm : ‖z ^ (-3 / 2 : ℂ)‖ = ‖z‖ ^ (-(3 / 2 : ℝ)) :=
      (congrArg (fun t : ℂ => ‖z ^ t‖) hExp).trans hExact
    rw [norm_smul, hNorm, Real.rpow_neg (norm_nonneg _)]
  have hE := (normalizedAiryR_uniform_first_correction hz hOne).trans
    (mul_le_mul_of_nonneg_left hR (airySectorErrorConstant_pos _).le)
  calc
    _ = ‖(normalizedAiryRNorm z - (1 - A)) + -A‖ := by congr 1; abel
    _ ≤ ‖normalizedAiryRNorm z - (1 - A)‖ + ‖A‖ := by
      simpa only [norm_neg] using norm_add_le (normalizedAiryRNorm z - (1 - A)) (-A)
    _ ≤ _ := (add_le_add hE hA.le).trans_eq (by rw [div_eq_mul_inv]; ring)

/-- The bare physical match is bounded by the inverse product of deformation scale and radius. -/
theorem exists_norm_kapaevAiryPhysicalMatch_scale_radius_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ} {u : ℂ}, 1 ≤ a → u ∈ slitPlane →
      1 ≤ ‖u‖ → ‖u‖ ≤ a → kapaevAiryCoordinate a u ∈ normalizedAiryDomain →
      ‖kapaevAirySaddlePhysicalMatch a 0 u - 1‖ ≤ C / (a * ‖u‖) := by
  obtain ⟨B, hB, hGauge⟩ := exists_norm_kapaevSaddleOuterGauge_pair_leftHalfPlane_le 0
  let C := (airySectorErrorConstant (Real.pi / 3) + ‖airyFirstMatrixCoefficient‖) / 3
  have hC : 0 ≤ C := by dsimp only [C]; positivity [airySectorErrorConstant_pos (Real.pi / 3)]
  refine ⟨4 * B ^ 2 * C, by positivity, ?_⟩
  intro a u ha hu hOne hDisk hZ
  have ha₀ := zero_lt_one.trans_le ha
  have hX := zero_lt_one.trans_le hOne
  let x := ‖u‖
  let z := kapaevAiryCoordinate a u
  let P := kapaevSaddleOuterGauge a 0 u
  let Q := kapaevSaddleOuterGaugeInv a 0 u
  let N := normalizedAiryRNorm z - 1
  have hPow₀ : 3 * a * x ^ (3 / 2 : ℝ) ≤ ‖z‖ ^ (3 / 2 : ℝ) :=
    norm_kapaevAiryCoordinate_rpow_lower ha₀ (by linarith only [ha₀, hDisk])
  have hZ₁ : 1 ≤ ‖z‖ := by
    by_contra! h
    have hLess := Real.rpow_lt_rpow (norm_nonneg z) h (by norm_num : (0 : ℝ) < 3 / 2)
    rw [Real.one_rpow] at hLess
    have hL : 1 ≤ 3 * a * x ^ (3 / 2 : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by linarith only [ha]) (Real.one_le_rpow hOne (by norm_num))
    linarith only [hL, hPow₀, hLess]
  have hN : ‖N‖ ≤ C / (a * x ^ (3 / 2 : ℝ)) := by
    have hPos : 0 < 3 * a * x ^ (3 / 2 : ℝ) := by positivity
    have hB' := norm_normalizedAiryRNorm_sub_one_le hZ hZ₁
    refine hB'.trans ((div_le_div_of_nonneg_left
      (add_nonneg (airySectorErrorConstant_pos _).le (norm_nonneg _)) hPos hPow₀).trans_eq ?_)
    dsimp only [C]
    ring
  have hInv' : P * Q = 1 := by
    simp [P, Q, kapaevSaddleOuterGauge, kapaevSaddleOuterGaugeInv,
      actualSaddleModel, (branchGauge_inverse (slitPlane_ne_zero hu)).2]
  have hM : kapaevAirySaddlePhysicalMatch a 0 u - 1 = P * N * Q := by
    rw [kapaevAirySaddlePhysicalMatch_eq ha₀ 0 hu, kapaevAirySaddleNormalizedLocalModel_eq ha₀,
      kapaevAiryNormalizedLocalR_eq ha₀ hu (by linarith only [hDisk, ha₀])
        (normalizedAiryDomain_ne_zero hZ)]
    change P * normalizedAiryRNorm z * Q - 1 = P * N * Q
    simp only [N, mul_sub, sub_mul, mul_one, hInv']
  obtain ⟨hP, hQ⟩ := hGauge ha hOne ((re_le_norm u).trans hDisk)
  rw [hM]
  calc
    _ ≤ 2 * ‖P * N‖ * ‖Q‖ := mat2_norm_mul_le _ _
    _ ≤ 2 * (2 * ‖P‖ * ‖N‖) * ‖Q‖ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mat2_norm_mul_le _ _) (by norm_num))
        (norm_nonneg _)
    _ ≤ 2 * (2 * (B * x ^ (1 / 4 : ℝ)) * (C / (a * x ^ (3 / 2 : ℝ)))) *
        (B * x ^ (1 / 4 : ℝ)) := by gcongr
    _ = _ := by
      have hPow : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) * x = x ^ (3 / 2 : ℝ) := by
        calc
          _ = x ^ ((1 / 4 : ℝ) + 1 / 4) * x ^ (1 : ℝ) := by rw [Real.rpow_add hX, Real.rpow_one]
          _ = _ := by
            rw [← Real.rpow_add hX, show (1 / 4 : ℝ) + 1 / 4 + 1 = 3 / 2 by norm_num]
      have hXP : x ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hX _).ne'
      field_simp [ha₀.ne', hX.ne', hXP]
      linear_combination 4 * B ^ 2 * C * hPow

end WP.Analysis.PainleveKapaevSaddleActual
