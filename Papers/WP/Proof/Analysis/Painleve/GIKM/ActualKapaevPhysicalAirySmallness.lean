import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPhysicalAiryMatch

/-! Uniform smallness of the physical matching-circle jump. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix PainleveInfinityActual PainleveKapaevActual ActualAiry
open scoped Matrix.Norms.Elementwise

private def saddleDiskMass : ℝ := ∫ q : ℝ, saddleGaussianBound q

private lemma saddleDiskMass_nonneg : 0 ≤ saddleDiskMass := by
  apply MeasureTheory.integral_nonneg
  intro q
  unfold saddleGaussianBound
  positivity

private def turningSaddleNormBound (σ : ℂ) : ℝ :=
  ‖(1 : Mat2)‖ + ‖σ / ((4 : ℂ) * (Real.pi : ℂ) * I)‖ * (3 / 2 * saddleDiskMass)

private lemma turningSaddleNormBound_nonneg (σ : ℂ) : 0 ≤ turningSaddleNormBound σ := by
  unfold turningSaddleNormBound
  positivity [saddleDiskMass_nonneg]

set_option maxHeartbeats 600000 in
-- The saddle integral and matrix norm estimates are on the same positive real scale.
private lemma norm_saddlePair_leftHalfPlane_le {a : ℝ} (ha : 1 ≤ a) (σ : ℂ) {z : ℂ}
    (hz : z.re ≤ -a) :
    let Q := (1 : Mat2) -
      (σ / ((4 : ℂ) * (Real.pi : ℂ) * I) * actualSaddleCauchy a z) • saddleModelMatrix a
    ‖actualSaddleModel a σ z‖ ≤ turningSaddleNormBound σ ∧ ‖Q‖ ≤ turningSaddleNormBound σ := by
  have hA : 0 < a := by linarith
  have hW := saddleWidth_pos hA
  let F := Real.exp (-(48 / 5 : ℝ) * saddleScale a)
  have hF : 0 ≤ F := (Real.exp_pos _).le
  have hF1 : F ≤ 1 := Real.exp_le_one_iff.mpr (by
    have h := saddleScale_pos hA
    linarith)
  have hR : a / saddleWidth a ≤ 1 := (div_le_one hW).mpr (saddleWidth_ge ha)
  have hN : ‖actualSaddleCauchy a z‖ * ‖saddleModelMatrix a‖ ≤ 3 / 2 * saddleDiskMass := calc
    _ ≤ (F / (2 * saddleWidth a) * saddleDiskMass) * (3 * a) :=
      mul_le_mul (norm_actualSaddleCauchy_leftHalfPlane_le ha hz) (norm_saddleModelMatrix_le ha)
        (norm_nonneg _) (by positivity [saddleDiskMass_nonneg])
    _ = (3 / 2 : ℝ) * (a / saddleWidth a * F) * saddleDiskMass := by ring
    _ ≤ _ := by
      have hOne := mul_le_mul hR hF1 hF (by norm_num : (0 : ℝ) ≤ 1)
      have hMass := mul_le_mul_of_nonneg_right hOne saddleDiskMass_nonneg
      nlinarith only [hMass]
  let T := (σ / ((4 : ℂ) * (Real.pi : ℂ) * I) * actualSaddleCauchy a z) • saddleModelMatrix a
  have hT : ‖T‖ ≤ ‖σ / ((4 : ℂ) * (Real.pi : ℂ) * I)‖ * (3 / 2 * saddleDiskMass) := by
    dsimp only [T]
    rw [norm_smul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hN (norm_nonneg _)
  change ‖1 + T‖ ≤ _ ∧ ‖1 - T‖ ≤ _
  exact ⟨(norm_add_le _ _).trans (add_le_add le_rfl hT),
    (norm_sub_le _ _).trans (add_le_add le_rfl hT)⟩

private lemma norm_branchGauge_pair_le {u : ℂ} (hu : 1 ≤ ‖u‖) :
    ‖branchGauge u‖ ≤ 2 * ‖infinityUnit‖ * ‖u‖ ^ (1 / 4 : ℝ) ∧
    ‖branchGaugeInv u‖ ≤ 2 * ‖infinityUnit‖ * ‖u‖ ^ (1 / 4 : ℝ) := by
  let q := branchQuarter u
  let U : ℝ := ‖u‖ ^ (1 / 4 : ℝ)
  have hq : ‖q‖ = U := by
    unfold q U branchQuarter
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, norm_cpow_real]
  have hU : 1 ≤ U := Real.one_le_rpow hu (by norm_num)
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hUi : U⁻¹ ≤ U := (inv_le_one_of_one_le₀ hU).trans hU
  have hDiag : ‖(!![q, 0; 0, q⁻¹] : Mat2)‖ ≤ U := by
    apply (Matrix.norm_le_iff (zero_le_one.trans hU)).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hq, hUi, hU₀]
  have hDiagInv : ‖(!![q⁻¹, 0; 0, q] : Mat2)‖ ≤ U := by
    apply (Matrix.norm_le_iff (zero_le_one.trans hU)).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hq, hUi, hU₀]
  change ‖(!![q, 0; 0, q⁻¹] : Mat2) * infinityUnit‖ ≤ _ ∧
    ‖infinityUnit * (!![q⁻¹, 0; 0, q] : Mat2)‖ ≤ _
  constructor
  · refine (mat2_norm_mul_le _ _).trans ?_
    rw [mul_right_comm (2 : ℝ)]
    gcongr
  · exact (mat2_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hDiagInv (by positivity))

/-- The original exterior gauge has a quarter-root bound on the full physical left half-plane. -/
theorem norm_kapaevSaddleOuterGauge_pair_leftHalfPlane_le {a : ℝ} (ha : 1 ≤ a) (σ : ℂ) {u : ℂ}
    (hOne : 1 ≤ ‖u‖) (hHalf : u.re ≤ a) :
    let C := 4 * turningSaddleNormBound σ * ‖infinityUnit‖
    ‖kapaevSaddleOuterGauge a σ u‖ ≤ C * ‖u‖ ^ (1 / 4 : ℝ) ∧
      ‖kapaevSaddleOuterGaugeInv a σ u‖ ≤ C * ‖u‖ ^ (1 / 4 : ℝ) := by
  let z := u - 2 * (a : ℂ)
  have hz : z.re ≤ -a := by
    dsimp only [z]
    simp only [sub_re, show (2 : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    linarith only [hHalf]
  have hB := turningSaddleNormBound_nonneg σ
  obtain ⟨hP, hQ⟩ := norm_saddlePair_leftHalfPlane_le ha σ hz
  obtain ⟨hG, hGi⟩ := norm_branchGauge_pair_le hOne
  constructor
  · unfold kapaevSaddleOuterGauge
    refine (mat2_norm_mul_le _ _).trans ?_
    calc
      _ ≤ 2 * turningSaddleNormBound σ * (2 * ‖infinityUnit‖ * ‖u‖ ^ (1 / 4 : ℝ)) := by gcongr
      _ = _ := by ring
  · unfold kapaevSaddleOuterGaugeInv
    refine (mat2_norm_mul_le _ _).trans ?_
    calc
      _ ≤ (2 * (2 * ‖infinityUnit‖ * ‖u‖ ^ (1 / 4 : ℝ))) * turningSaddleNormBound σ := by gcongr
      _ = _ := by ring

/-- The physical outer gauge and its inverse have the same quarter-root bound. -/
theorem norm_kapaevSaddleOuterGauge_pair_le {a : ℝ} (ha : 1 ≤ a) (σ : ℂ) {u : ℂ}
    (hOne : 1 ≤ ‖u‖) (hDisk : ‖u‖ ≤ a) :
    let C := 4 * turningSaddleNormBound σ * ‖infinityUnit‖
    ‖kapaevSaddleOuterGauge a σ u‖ ≤ C * ‖u‖ ^ (1 / 4 : ℝ) ∧
      ‖kapaevSaddleOuterGaugeInv a σ u‖ ≤ C * ‖u‖ ^ (1 / 4 : ℝ) := by
  exact norm_kapaevSaddleOuterGauge_pair_leftHalfPlane_le ha σ hOne
    ((Complex.re_le_norm u).trans hDisk)

/-- A fixed saddle multiplier gives one left-half-plane bound for the gauge and its inverse. -/
theorem exists_norm_kapaevSaddleOuterGauge_pair_leftHalfPlane_le (σ : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ} {u : ℂ}, 1 ≤ a → 1 ≤ ‖u‖ → u.re ≤ a →
      ‖kapaevSaddleOuterGauge a σ u‖ ≤ C * ‖u‖ ^ (1 / 4 : ℝ) ∧
        ‖kapaevSaddleOuterGaugeInv a σ u‖ ≤ C * ‖u‖ ^ (1 / 4 : ℝ) := by
  refine ⟨4 * turningSaddleNormBound σ * ‖infinityUnit‖, by positivity [turningSaddleNormBound_nonneg σ],
    ?_⟩
  intro a u ha hOne hHalf
  exact norm_kapaevSaddleOuterGauge_pair_leftHalfPlane_le ha σ hOne hHalf

private lemma kapaevSaddleOuterGauge_mul_inv {a : ℝ} (ha : 0 < a) (σ : ℂ) {u : ℂ}
    (hu : u ∈ slitPlane) :
    kapaevSaddleOuterGauge a σ u * kapaevSaddleOuterGaugeInv a σ u = 1 := by
  let z := u - 2 * (a : ℂ)
  let P := actualSaddleModel a σ z
  let Q := (1 : Mat2) -
    (σ / ((4 : ℂ) * (Real.pi : ℂ) * I) * actualSaddleCauchy a z) • saddleModelMatrix a
  change (P * branchGauge u) * (branchGaugeInv u * Q) = 1
  calc
    _ = P * ((branchGauge u * branchGaugeInv u) * Q) := by simp only [mul_assoc]
    _ = _ := by
      rw [(branchGauge_inverse (slitPlane_ne_zero hu)).2, one_mul,
        (actualSaddleModel_inverse ha σ z).1]

private lemma norm_kapaevAirySaddleNormalizedLocalModel_sub_one_le {a : ℝ} (ha : 1 ≤ a) (σ : ℂ)
    {u : ℂ} (hu : u ∈ slitPlane) (hOne : 1 ≤ ‖u‖) (hDisk : ‖u‖ ≤ a)
    (hRay : kapaevAiryCoordinate a u ∈ normalizedAiryDomain) :
    ‖kapaevAirySaddleNormalizedLocalModel a σ u - 1‖ ≤
      (airySectorErrorConstant (Real.pi / 3) / 9 + ‖airyFirstMatrixCoefficient‖) *
        ‖u‖ ^ (-(3 / 2) : ℝ) := by
  have ha₀ : 0 < a := by linarith
  have hu₀ : 0 < ‖u‖ := zero_lt_one.trans_le hOne
  let z := kapaevAiryCoordinate a u
  let C := airySectorErrorConstant (Real.pi / 3)
  have hC : 0 ≤ C := (airySectorErrorConstant_pos _).le
  have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ ha
  have hu3 : 1 ≤ ‖u‖ ^ 3 := one_le_pow₀ hOne
  have hLarge : 1 ≤ 9 * a ^ 2 * ‖u‖ ^ 3 := by
    nlinarith only [mul_le_mul ha2 hu3 (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg a)]
  have hCub : 9 * a ^ 2 * ‖u‖ ^ 3 ≤ ‖z‖ ^ 3 :=
    norm_kapaevAiryCoordinate_cubed_lower ha₀ (by linarith)
  have hLe : ‖u‖ ≤ ‖z‖ := by
    by_contra! h
    have h₁ := pow_lt_pow_left₀ h (norm_nonneg z) (by norm_num : (3 : ℕ) ≠ 0)
    have h₂ := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 9 * a ^ 2 by linarith)
      (pow_nonneg (norm_nonneg u) 3)
    nlinarith only [h₁, h₂, hCub]
  let N := kapaevAirySaddleNormalizedLocalModel a σ u
  let B : Mat2 := z ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient
  have hMatch : ‖N - (1 - B)‖ ≤ C / (9 * a ^ 2 * ‖u‖ ^ 3) :=
    kapaevAirySaddleLocalModel_matching ha₀ σ hu hDisk hLarge hRay
  have hCoeff : ‖B‖ ≤ ‖u‖ ^ (-(3 / 2) : ℝ) * ‖airyFirstMatrixCoefficient‖ := by
    dsimp [B]
    rw [norm_smul, show (-3 / 2 : ℂ) = ((-(3 / 2) : ℝ) : ℂ) by norm_num, norm_cpow_real]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hu₀ hLe (by norm_num)) (norm_nonneg _)
  have hError : C / (9 * a ^ 2 * ‖u‖ ^ 3) ≤ (C / 9) * ‖u‖ ^ (-(3 / 2) : ℝ) := calc
    _ ≤ C / (9 * ‖u‖ ^ 3) := by
      apply div_le_div_of_nonneg_left hC (by positivity)
      have h := mul_le_mul_of_nonneg_right ha2 (by positivity : 0 ≤ ‖u‖ ^ 3)
      nlinarith only [h]
    _ = (C / 9) * ‖u‖ ^ (-(3 : ℝ)) := by
      rw [Real.rpow_neg (norm_nonneg _),
        show ‖u‖ ^ (3 : ℝ) = ‖u‖ ^ (3 : ℕ) from Real.rpow_natCast _ _]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)) (by positivity)
  change ‖N - 1‖ ≤ _
  calc
    _ = ‖(N - (1 - B)) - B‖ := by congr 1; abel
    _ ≤ ‖N - (1 - B)‖ + ‖B‖ := norm_sub_le _ _
    _ ≤ _ := by
      have h := add_le_add (hMatch.trans hError) hCoeff
      dsimp [C] at h
      convert h using 1
      ring

/-- The literal physical Airy comparison is uniformly close to the identity
in the original outer gauge, with an inverse-radius bound. -/
theorem exists_norm_kapaevAirySaddlePhysicalMatch_sub_one_le (σ : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ} {u : ℂ}, 1 ≤ a → u ∈ slitPlane →
      1 ≤ ‖u‖ → ‖u‖ ≤ a → kapaevAiryCoordinate a u ∈ normalizedAiryDomain →
      ‖kapaevAirySaddlePhysicalMatch a σ u - 1‖ ≤ C / ‖u‖ := by
  let A := 4 * turningSaddleNormBound σ * ‖infinityUnit‖
  let C := airySectorErrorConstant (Real.pi / 3) / 9 + ‖airyFirstMatrixCoefficient‖
  have hC : 0 ≤ C := by dsimp [C]; positivity [airySectorErrorConstant_pos (Real.pi / 3)]
  have hA : 0 ≤ A := by dsimp [A]; positivity [turningSaddleNormBound_nonneg σ]
  refine ⟨4 * A ^ 2 * C, by positivity, ?_⟩
  intro a u ha hu hOne hDisk hRay
  have ha₀ : 0 < a := by linarith
  have hu₀ : 0 < ‖u‖ := zero_lt_one.trans_le hOne
  let H := kapaevSaddleOuterGauge a σ u
  let K := kapaevSaddleOuterGaugeInv a σ u
  let D := kapaevAirySaddleNormalizedLocalModel a σ u - 1
  let x := ‖u‖
  have hId : H * K = 1 := kapaevSaddleOuterGauge_mul_inv ha₀ σ hu
  have hMatch : kapaevAirySaddlePhysicalMatch a σ u - 1 = H * D * K := by
    rw [kapaevAirySaddlePhysicalMatch_eq ha₀ σ hu]
    change H * kapaevAirySaddleNormalizedLocalModel a σ u * K - 1 = H * D * K
    simp only [D, mul_sub, sub_mul, mul_one, hId]
  have hNorm : ‖D‖ ≤ C * x ^ (-(3 / 2) : ℝ) :=
    norm_kapaevAirySaddleNormalizedLocalModel_sub_one_le ha σ hu hOne hDisk hRay
  obtain ⟨hGauge, hInv⟩ := norm_kapaevSaddleOuterGauge_pair_le ha σ hOne hDisk
  have hPower : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) * x ^ (-(3 / 2) : ℝ) = x⁻¹ := by
    rw [← Real.rpow_add hu₀, ← Real.rpow_add hu₀]
    norm_num [Real.rpow_neg_one, x]
  rw [hMatch]
  calc
    _ ≤ 2 * ‖H * D‖ * ‖K‖ := mat2_norm_mul_le _ _
    _ ≤ 2 * (2 * ‖H‖ * ‖D‖) * ‖K‖ := by gcongr; exact mat2_norm_mul_le H D
    _ ≤ 2 * (2 * (A * x ^ (1 / 4 : ℝ)) * (C * x ^ (-(3 / 2) : ℝ))) *
        (A * x ^ (1 / 4 : ℝ)) := by gcongr
    _ = (4 * A ^ 2 * C) * (x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) * x ^ (-(3 / 2) : ℝ)) := by ring
    _ = _ := by rw [hPower, div_eq_mul_inv]

end WP.Analysis.PainleveKapaevSaddleActual
