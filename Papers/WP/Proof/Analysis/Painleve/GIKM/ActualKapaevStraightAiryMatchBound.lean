import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevAiryScaledMatch
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevStraightAiryMatch

/-! The deformation scale retained after straightening the Airy rays. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix ActualAiry PainleveKapaevActual PainleveInfinityActual
open scoped Matrix.Norms.Elementwise

private lemma norm_kapaevExteriorStokesResidual_le {s : ℂ} (hs : ‖s‖ ≤ 1) :
    ‖kapaevExteriorStokesResidual s‖ ≤ 1 := by
  apply (Matrix.norm_le_iff (by norm_num)).mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [kapaevExteriorStokesResidual, hs]

private lemma kapaevG_re_ge_radius_mul_scale {a : ℝ} (ha : 0 < a) {u : ℂ}
    (hu : u ∈ slitPlane) (hOne : 1 ≤ ‖u‖) (hNorm : ‖u‖ ≤ a)
    (hAngles : 2 * Real.pi / 3 ≤ |arg u| ∧
      |arg (kapaevAiryCoordinate a u)| ≤ 2 * Real.pi / 3) :
    a * ‖u‖ ≤ (kapaevG a (u - 2 * (a : ℂ))).re := by
  let z := kapaevAiryCoordinate a u
  have hPhase := kapaevG_re_ge_on_left_airy_alignment ha hu hNorm hAngles.1 hAngles.2
  have hCub := norm_kapaevAiryCoordinate_cubed_lower ha (u := u) (by linarith only [hNorm, ha])
  have hRpow : (‖z‖ ^ (3 / 2 : ℝ)) ^ 2 = ‖z‖ ^ 3 := by
    rw [← Real.rpow_mul_natCast (norm_nonneg _) (3 / 2 : ℝ) 2]
    norm_num
  have hSq : (3 * a * ‖u‖) ^ 2 ≤ (‖z‖ ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [hRpow]
    calc
      _ = (9 * a ^ 2 * ‖u‖ ^ 2) * 1 := by ring
      _ ≤ (9 * a ^ 2 * ‖u‖ ^ 2) * ‖u‖ := mul_le_mul_of_nonneg_left hOne (by positivity)
      _ = 9 * a ^ 2 * ‖u‖ ^ 3 := by ring
      _ ≤ _ := hCub
  have hY := (sq_le_sq₀ (by positivity : 0 ≤ 3 * a * ‖u‖)
    (Real.rpow_nonneg (norm_nonneg z) _)).mp hSq
  change ‖z‖ ^ (3 / 2 : ℝ) / 3 ≤ (kapaevG a (u - 2 * (a : ℂ))).re at hPhase
  linarith only [hPhase, hY]

private lemma norm_kapaevAiryAlignmentResidual_scale_radius_le {B a : ℝ} {u s : ℂ}
    (hB : 0 ≤ B) (ha : 1 ≤ a) (hOne : 1 ≤ ‖u‖)
    (hG : ‖branchGauge u‖ ≤ B * ‖u‖ ^ (1 / 4 : ℝ))
    (hGi : ‖branchGaugeInv u‖ ≤ B * ‖u‖ ^ (1 / 4 : ℝ))
    (hs : s = 0 ∨ s = I ∨ s = -I)
    (hPhase : s ≠ 0 → a * ‖u‖ ≤ (kapaevG a (u - 2 * (a : ℂ))).re) :
    ‖kapaevAiryAlignmentResidual a u s‖ ≤ 4 * B ^ 2 / (a * ‖u‖) := by
  by_cases hZero : s = 0
  · subst s
    have hN : kapaevExteriorStokesResidual 0 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [kapaevExteriorStokesResidual]
    simp [kapaevAiryAlignmentResidual, hN]
    positivity
  have hs₁ : ‖s‖ ≤ 1 := by
    rcases hs with rfl | rfl | rfl <;> simp
  let x := ‖u‖
  let G := kapaevG a (u - 2 * (a : ℂ))
  let N := kapaevExteriorStokesResidual s
  have hx : 0 < x := zero_lt_one.trans_le hOne
  have hB1 := (mat2_norm_mul_le (branchGauge u) N).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hG (by norm_num)) (norm_kapaevExteriorStokesResidual_le hs₁)
      (norm_nonneg _) (by positivity))
  have hConj : ‖branchGauge u * N * branchGaugeInv u‖ ≤ 4 * B ^ 2 * x := by
    have hPow : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) ≤ x := by
      rw [← Real.rpow_add hx, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
      exact (Real.rpow_le_rpow_of_exponent_le hOne (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one x)
    calc
      _ ≤ 2 * ‖branchGauge u * N‖ * ‖branchGaugeInv u‖ := mat2_norm_mul_le _ _
      _ ≤ 2 * (2 * (B * x ^ (1 / 4 : ℝ)) * 1) * (B * x ^ (1 / 4 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hB1 (by norm_num)) hGi (norm_nonneg _) (by positivity)
      _ = 4 * B ^ 2 * (x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)
  have hE : ‖exp (-2 * G)‖ ≤ Real.exp (-2 * (a * x)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have h := hPhase hZero
    change a * x ≤ G.re at h
    rw [show (-2 : ℂ) * G = ((-2 : ℝ) : ℂ) * G by norm_num, re_ofReal_mul]
    linarith only [h]
  have hAX : 0 < a * x := mul_pos (zero_lt_one.trans_le ha) hx
  have hExp : a * x ≤ Real.exp (a * x) :=
    (by linarith : a * x ≤ a * x + 1).trans (Real.add_one_le_exp _)
  have hInv : Real.exp (-2 * (a * x)) ≤ ((a * x) ^ 2)⁻¹ := by
    rw [show -2 * (a * x) = -(a * x + a * x) by ring, Real.exp_neg, Real.exp_add, ← pow_two]
    exact inv_anti₀ (sq_pos_of_pos hAX) (pow_le_pow_left₀ hAX.le hExp 2)
  rw [kapaevAiryAlignmentResidual, norm_smul]
  calc
    _ ≤ Real.exp (-2 * (a * x)) * (4 * B ^ 2 * x) :=
      mul_le_mul hE hConj (norm_nonneg _) (by positivity)
    _ ≤ ((a * x) ^ 2)⁻¹ * (4 * B ^ 2 * x) := mul_le_mul_of_nonneg_right hInv (by positivity)
    _ = 4 * B ^ 2 / (a * (a * x)) := by
      field_simp [(zero_lt_one.trans_le ha).ne', hx.ne']
    _ ≤ 4 * B ^ 2 / (a * x) :=
      div_le_div_of_nonneg_left (by positivity) hAX (le_mul_of_one_le_left hAX.le ha)

/-- Straightening retains the inverse product of the deformation scale and radius. -/
theorem exists_norm_kapaevStraightAiryMatch_scale_radius_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ} {u : ℂ}, 1 ≤ a → u ∈ slitPlane →
      1 ≤ ‖u‖ → ‖u‖ ≤ a → u ∈ normalizedAiryDomain →
      kapaevAiryCoordinate a u ∈ normalizedAiryDomain →
      ‖kapaevStraightAiryMatch a u - 1‖ ≤ C / (a * ‖u‖) := by
  obtain ⟨C, hC, hMatch⟩ := exists_norm_kapaevAiryPhysicalMatch_scale_radius_le
  obtain ⟨B, hB, hGauge⟩ := exists_norm_kapaevSaddleOuterGauge_pair_leftHalfPlane_le 0
  refine ⟨C + 2 * (C + 1) * (4 * B ^ 2), by positivity, ?_⟩
  intro a u ha hu hOne hNorm hU hZ
  have ha₀ := zero_lt_one.trans_le ha
  have hu₀ := zero_lt_one.trans_le hOne
  obtain ⟨s, hs, hEq, hAngles⟩ := kapaevStraightAiryMatch_eq_adjusted ha₀ hu hNorm hU hZ
  let M := kapaevAirySaddlePhysicalMatch a 0 u
  let D := kapaevAiryAlignmentResidual a u s
  have hSmall := hMatch ha hu hOne hNorm hZ
  have hM : ‖M‖ ≤ C + 1 := by
    have h₀ := (norm_add_le (M - 1) (1 : Mat2)).trans
      (add_le_add hSmall (le_refl ‖(1 : Mat2)‖))
    have hAX := mul_pos ha₀ hu₀
    have hAX₁ := one_le_mul_of_one_le_of_one_le ha hOne
    have h₁ : C / (a * ‖u‖) ≤ C := (div_le_iff₀ hAX).mpr (le_mul_of_one_le_right hC hAX₁)
    simpa only [sub_add_cancel, norm_one] using h₀.trans (add_le_add h₁ (le_refl ‖(1 : Mat2)‖))
  have hG := hGauge ha hOne ((re_le_norm u).trans hNorm)
  have hG₀ : kapaevSaddleOuterGauge a 0 u = branchGauge u := by
    simp [kapaevSaddleOuterGauge, actualSaddleModel]
  have hGi₀ : kapaevSaddleOuterGaugeInv a 0 u = branchGaugeInv u := by
    simp [kapaevSaddleOuterGaugeInv]
  rw [hG₀, hGi₀] at hG
  have hD := norm_kapaevAiryAlignmentResidual_scale_radius_le hB ha hOne hG.1 hG.2 hs
    (fun h => kapaevG_re_ge_radius_mul_scale ha₀ hu hOne hNorm (hAngles h))
  rw [hEq]
  change ‖M * (1 + D) - 1‖ ≤ _
  rw [mul_add, mul_one, add_sub_right_comm]
  calc
    _ ≤ ‖M - 1‖ + ‖M * D‖ := norm_add_le _ _
    _ ≤ C / (a * ‖u‖) + 2 * (C + 1) * (4 * B ^ 2 / (a * ‖u‖)) := by
      refine add_le_add hSmall ((mat2_norm_mul_le M D).trans ?_)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num)) hD
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The exact straight-circle match satisfies a uniform inverse-radius bound. -/
theorem exists_norm_kapaevStraightAiryMatch_sub_one_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ} {u : ℂ}, 1 ≤ a → u ∈ slitPlane →
      1 ≤ ‖u‖ → ‖u‖ ≤ a → u ∈ normalizedAiryDomain →
      kapaevAiryCoordinate a u ∈ normalizedAiryDomain →
      ‖kapaevStraightAiryMatch a u - 1‖ ≤ C / ‖u‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_kapaevStraightAiryMatch_scale_radius_le
  refine ⟨C, hC, fun ha hu hOne hDisk hU hZ => (h ha hu hOne hDisk hU hZ).trans ?_⟩
  exact div_le_div_of_nonneg_left hC (zero_lt_one.trans_le hOne)
    (le_mul_of_one_le_left (norm_nonneg _) ha)

end WP.Analysis.PainleveKapaevSaddleActual
