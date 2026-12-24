import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentNonlinearRemainder
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevOrderedHamiltonian

/-! Bounds on every original coefficient entry, including the one mixed by the Hamiltonian shear. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter PainleveKapaevActual
open scoped NNReal Topology Matrix.Norms.Elementwise

private def coefficientHalfDecay (a : ℝ) := Real.exp (-(24 / 5 : ℝ) * saddleScale a)

theorem exists_norm_kapaevFiveComponentLinearCoefficient_sub_entries_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) (σ τ : ℂ) (i j : Fin 2),
      ‖kapaevFiveComponentCauchyCoefficient a ρ (kapaevFiveComponentResidualDensity h σ i j) -
        kapaevFiveComponentCauchyCoefficient a ρ (kapaevFiveComponentResidualDensity h τ i j)‖ ≤
        C * ‖σ - τ‖ * Real.sqrt a * coefficientHalfDecay a ^ 2 := by
  obtain ⟨A, hA, hCoef⟩ := exists_norm_kapaevFiveComponentCauchyCoefficient_saddleOnly_le
  obtain ⟨B, hB, hNorm⟩ := exists_norm_kapaevVariableSaddleResidualDensity_gaussian_le
  refine ⟨A * B, mul_nonneg hA hB, ?_⟩
  intro a ρ h σ τ i j
  rw [← kapaevFiveComponentCauchyCoefficient_sub h, kapaevFiveComponentResidualDensity_sub]
  refine ((hCoef h _).trans (mul_le_mul_of_nonneg_left (hNorm h.large (σ - τ) i j) (by positivity))).trans_eq ?_
  unfold coefficientHalfDecay
  ring

private lemma norm_scaled_coefficient_sub_le {a C : ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C) (e : ℂ)
    (he : ‖e‖ ≤ C * Real.sqrt a * coefficientHalfDecay a ^ 2) :
    ‖kapaevOrderedSaddleWeight a * e‖ ≤ C * (a * Real.sqrt a) := by
  have ha₀ := zero_lt_one.trans_le ha
  have hr : 0 ≤ Real.rpow a (1 / 4 : ℝ) := Real.rpow_nonneg ha₀.le _
  have hPow : Real.rpow a (1 / 4 : ℝ) ≤ a := by
    simpa only [Real.rpow_eq_pow, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le ha (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hExp : ‖exp (-2 * kapaevG a a)‖ * coefficientHalfDecay a ^ 2 = 1 := by
    rw [Complex.norm_exp, kapaevG_saddle ha₀, coefficientHalfDecay, pow_two, ← Real.exp_add,
      ← Real.exp_add]
    rw [show ((-2 : ℂ) * (↑(-(24 / 5 : ℝ) * saddleScale a) : ℂ)).re +
        (-(24 / 5 : ℝ) * saddleScale a + -(24 / 5 : ℝ) * saddleScale a) = 0 by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; norm_num; ring, Real.exp_zero]
  rw [kapaevOrderedSaddleWeight, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  calc
    _ ≤ (Real.rpow a (1 / 4 : ℝ) * ‖exp (-2 * kapaevG a a)‖) *
        (C * Real.sqrt a * coefficientHalfDecay a ^ 2) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = (‖exp (-2 * kapaevG a a)‖ * coefficientHalfDecay a ^ 2) *
        (C * Real.sqrt a * Real.rpow a (1 / 4 : ℝ)) := by ring
    _ = C * Real.sqrt a * Real.rpow a (1 / 4 : ℝ) := by rw [hExp, one_mul]
    _ ≤ C * (a * Real.sqrt a) :=
      (mul_le_mul_of_nonneg_left hPow (mul_nonneg hC (Real.sqrt_nonneg _))).trans_eq (by ring)

/-- At large scale the off-diagonal variation obeys the exact inverse-square shear estimate. -/
theorem tendsto_scaled_kapaevFiveComponentCoefficient_mul_of_quadratic_bound
    (b e : ℝ → ℂ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : ∀ᶠ a : ℝ in atTop, ‖b a‖ ≤ B / a ^ 2)
    (he : ∀ᶠ a : ℝ in atTop, ‖e a‖ ≤ C * Real.sqrt a * coefficientHalfDecay a ^ 2) :
    Tendsto (fun a : ℝ => kapaevOrderedSaddleWeight a * (b a * e a)) atTop (𝓝 0) := by
  have hDecay : Tendsto (fun a : ℝ => (B * C) * Real.rpow a (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_eq_pow, mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (B * C)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hDecay
  filter_upwards [eventually_ge_atTop (1 : ℝ), hb, he] with a ha hb' he'
  have ha₀ := zero_lt_one.trans_le ha
  rw [mul_left_comm, norm_mul]
  calc
    _ ≤ (B / a ^ 2) * (C * (a * Real.sqrt a)) :=
      mul_le_mul hb' (norm_scaled_coefficient_sub_le ha hC (e a) he') (norm_nonneg _) (by positivity)
    _ = (B * C) * (Real.sqrt a / a) := by field_simp [ha₀.ne']
    _ = _ := by
      simp only [Real.rpow_eq_pow]
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ha₀]
      congr 2
      norm_num

end WP.Analysis.PainleveKapaevSaddleActual
