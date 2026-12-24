import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedAnalyticCauchy

/-! The first spectral coefficient of the corrected original saddle model. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

/-- The mixed correction coefficient with its original matrix entries. -/
def kapaevMixedCorrectionMatrixCoefficient (a ρ : ℝ) (f : KapaevMixedMatrixDensity) : Mat2 :=
  fun i j => kapaevMixedPhysicalCauchyCoefficient a ρ (f i j)

theorem tendsto_kapaevMixedCorrectionMatrix_coefficient {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevMixedMatrixDensity) :
    Tendsto (fun r : ℝ => -(r : ℂ) • (kapaevMixedCorrectionMatrix a ρ f (-(r : ℂ)) - 1)) atTop
      (𝓝 (kapaevMixedCorrectionMatrixCoefficient a ρ f)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact tendsto_kapaevMixedCorrectionMatrix_entry_coefficient h f i j

private lemma tendsto_actualSaddleModel_negative {a : ℝ} (ha : 0 < a) (σ : ℂ) :
    Tendsto (fun r : ℝ => actualSaddleModel a σ (-(r : ℂ))) atTop (𝓝 1) := by
  have hInv : Tendsto (fun r : ℝ => (-(r : ℂ))⁻¹) atTop (𝓝 0) := by
    simpa only [ofReal_inv, ofReal_zero, inv_neg, Function.comp_def, neg_zero] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0))).neg
  have hl := hInv.smul (actualSaddleModel_coefficient ha σ)
  rw [zero_smul] at hl
  have hd : Tendsto (fun r : ℝ => actualSaddleModel a σ (-(r : ℂ)) - 1) atTop (𝓝 0) := by
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hr₀ : (-(r : ℂ)) ≠ 0 := neg_ne_zero.mpr (ofReal_ne_zero.mpr hr.ne')
    exact (smul_smul _ _ _).trans (by rw [inv_mul_cancel₀ hr₀, one_smul])
  simpa only [sub_add_cancel, zero_add] using hd.add_const (1 : Mat2)

/-- The original outer-model product has first coefficient equal to the
sum of the two literal coefficients, with the same orientation and normalization. -/
theorem tendsto_kapaevMixedOuterCorrection_coefficient {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevMixedMatrixDensity) (σ : ℂ) :
    Tendsto (fun r : ℝ => -(r : ℂ) •
      (kapaevMixedCorrectionMatrix a ρ f (-(r : ℂ)) * actualSaddleModel a σ (-(r : ℂ)) - 1))
      atTop (𝓝 (kapaevMixedCorrectionMatrixCoefficient a ρ f + actualSaddleP1 a σ)) := by
  have hR := tendsto_kapaevMixedCorrectionMatrix_coefficient h f
  have hP := actualSaddleModel_coefficient h.positiveScale σ
  have hNorm := tendsto_actualSaddleModel_negative h.positiveScale σ
  have hl := (hR.mul hNorm).add hP
  rw [mul_one] at hl
  apply hl.congr
  intro r
  let R := kapaevMixedCorrectionMatrix a ρ f (-(r : ℂ))
  let P := actualSaddleModel a σ (-(r : ℂ))
  have hSplit : (R - 1) * P + (P - 1) = R * P - 1 := by
    rw [sub_mul, one_mul]
    abel
  change ((-(r : ℂ)) • (R - 1)) * P + (-(r : ℂ)) • (P - 1) = (-(r : ℂ)) • (R * P - 1)
  rw [Matrix.smul_mul, ← smul_add, hSplit]

end WP.Analysis.PainleveKapaevSaddleActual
