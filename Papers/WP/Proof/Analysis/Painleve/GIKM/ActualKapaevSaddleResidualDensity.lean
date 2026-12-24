import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevHalfPhase

/-! The original nilpotent saddle jump after factoring out its literal analytic half-phase. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory
open scoped NNReal Matrix.Norms.Elementwise

/-- The original saddle jump with one original exponential half restored by the contour operator. -/
def kapaevSaddleResidualDensity {a : ℝ} (ha : 0 < a) (σ : ℂ) : SaddleMatrixDensity :=
  fun i j => (σ / 2 * saddleModelMatrix a i j) • kapaevSaddleHalfPhaseDensity ha

/-- This residual uses the actual saddle matrix and the exact complex half-phase. -/
theorem kapaevSaddleResidualDensity_ae {a : ℝ} (ha : 0 < a) (σ : ℂ) (i j : Fin 2) :
    (kapaevSaddleResidualDensity ha σ i j : ℝ → ℂ) =ᵐ[(volume : Measure ℝ)]
      fun q => (σ / 2 * saddleModelMatrix a i j) * kapaevSaddleHalfPhase a q := by
  filter_upwards [Lp.coeFn_smul (σ / 2 * saddleModelMatrix a i j) (kapaevSaddleHalfPhaseDensity ha),
    kapaevSaddleHalfPhaseDensity_ae ha] with q hq hPhase
  rw [kapaevSaddleResidualDensity, hq, Pi.smul_apply, smul_eq_mul, hPhase]

/-- Multiplying by the split factor gives exactly the original saddle-model jump entries. -/
theorem kapaevSaddleResidualDensity_restore_ae {a : ℝ} (ha : 0 < a) (σ : ℂ) (i j : Fin 2) :
    (fun q => kapaevSaddleResidualDensity ha σ i j q * kapaevSaddleHalfPhase a q) =ᵐ[(volume : Measure ℝ)]
      saddleModelJumpDensity ha σ i j := by
  filter_upwards [kapaevSaddleResidualDensity_ae ha σ i j, saddleModelJumpDensity_ae ha σ i j]
    with q hq hFull
  rw [hq, hFull, mul_assoc, ← pow_two, kapaevSaddleHalfPhase_sq]

/-- The original saddle residual is bounded by the remaining half of its true Gaussian phase. -/
theorem norm_kapaevSaddleResidualDensity_le {a : ℝ} (ha : 0 < a) (σ : ℂ) (i j : Fin 2) :
    ∀ᵐ q ∂(volume : Measure ℝ), ‖kapaevSaddleResidualDensity ha σ i j q‖ ≤
      ‖σ‖ / 2 * ‖saddleModelMatrix a‖ * Real.exp (-(24 / 5 : ℝ) * saddleScale a) := by
  filter_upwards [kapaevSaddleResidualDensity_ae ha σ i j] with q hq
  have hNeg : -(144 / 5 : ℝ) * saddleScale a * q ^ 2 ≤ 0 := by
    have h := mul_nonneg (saddleScale_pos ha).le (sq_nonneg q)
    nlinarith only [h]
  have hExp : ‖kapaevSaddleHalfPhase a q‖ ≤ Real.exp (-(24 / 5 : ℝ) * saddleScale a) :=
    (norm_kapaevSaddleHalfPhase_le ha q).trans (mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr hNeg))
  rw [hq, norm_mul, norm_mul, norm_div, Complex.norm_two]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Matrix.norm_entry_le_entrywise_sup_norm _)
    (by positivity)) hExp (norm_nonneg _) (by positivity)

end WP.Analysis.PainleveKapaevSaddleActual
