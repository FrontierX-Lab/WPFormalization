import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleContour

/-! Quantitative monotonicity of the exact phase on the two original saddle arms. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Set

private lemma saddleCore_even (q : ℝ) : saddleCore (-q) = saddleCore q := by
  simp [saddleCore, saddleP, saddleD, show (-q) ^ 4 = q ^ 4 by ring]

private lemma saddleD_mono_nonneg {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    saddleD p ≤ saddleD q := by
  have h2 := pow_le_pow_left₀ hp hpq 2
  have h4 := pow_le_pow_left₀ hp hpq 4
  unfold saddleD
  exact Real.sqrt_le_sqrt (by linarith)

private lemma saddleP_mono_nonneg {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    saddleP p ≤ saddleP q := by
  have h2 := pow_le_pow_left₀ hp hpq 2
  have hD := saddleD_mono_nonneg hp hpq
  unfold saddleP
  exact Real.sqrt_le_sqrt (by linarith)

/-- The exact dimensionless real phase drops at least at the stated fourth-power secant rate. -/
theorem saddleCore_steepest_secant {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    (288 / 5 : ℝ) * p ^ 4 * (q - p) ≤ saddleCore p - saddleCore q := by
  have h2 := pow_le_pow_left₀ hp hpq 2
  have h4 := pow_le_pow_left₀ hp hpq 4
  have hD := saddleD_mono_nonneg hp hpq
  have hP := saddleP_mono_nonneg hp hpq
  have hDp := saddleD_ge_one p
  have hPp := saddleP_ge_one p
  have hDp' := saddleD_ge_sq p
  have hPp' := (le_abs_self p).trans (saddleP_ge_abs p)
  have hHead : saddleP p * (1 + saddleD p + (48 / 5 : ℝ) * p ^ 4) ≤
      saddleP q * (1 + saddleD q + (48 / 5 : ℝ) * q ^ 4) :=
    mul_le_mul hP (by linarith) (by positivity) (by linarith)
  have hPD : saddleP p * saddleD p ≤ saddleP q * saddleD q :=
    mul_le_mul hP hD (by linarith) (by linarith)
  have hLarge : p ^ 3 ≤ saddleP p * saddleD p := by
    rw [pow_succ' p 2]
    exact mul_le_mul hPp' hDp' (sq_nonneg p) (by linarith)
  have hDiff : 2 * p * (q - p) ≤ q ^ 2 - p ^ 2 := by nlinarith [sq_nonneg (q - p)]
  have hSecant : 2 * p ^ 4 * (q - p) ≤
      (saddleP q * saddleD q) * q ^ 2 - (saddleP p * saddleD p) * p ^ 2 := calc
    _ = p ^ 3 * (2 * p * (q - p)) := by ring
    _ ≤ (saddleP p * saddleD p) * (q ^ 2 - p ^ 2) :=
      mul_le_mul hLarge hDiff (by positivity) (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hPD (sq_nonneg q)
      rw [mul_sub]
      linarith
  unfold saddleCore
  nlinarith only [hHead, hSecant]

/-- The same oriented secant bound holds on either of the original physical saddle arms. -/
theorem kapaevG_saddle_arm_steepest_secant {a p q : ℝ} (ha : 0 < a)
    (hp : 0 ≤ p) (hpq : p ≤ q) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (288 / 5 : ℝ) * saddleScale a * p ^ 4 * (q - p) ≤
      (kapaevG a (saddleContour a (σ * p))).re -
        (kapaevG a (saddleContour a (σ * q))).re := by
  rw [kapaevG_contour ha, kapaevG_contour ha, ofReal_re, ofReal_re, ← mul_sub]
  have hScale : 0 ≤ saddleScale a := by unfold saddleScale; positivity
  rcases hσ with rfl | rfl
  · simp only [one_mul]
    convert mul_le_mul_of_nonneg_left (saddleCore_steepest_secant hp hpq) hScale using 1; ring
  · simp only [neg_one_mul, saddleCore_even]
    convert mul_le_mul_of_nonneg_left (saddleCore_steepest_secant hp hpq) hScale using 1; ring

end WP.Analysis.PainleveKapaevSaddleActual
