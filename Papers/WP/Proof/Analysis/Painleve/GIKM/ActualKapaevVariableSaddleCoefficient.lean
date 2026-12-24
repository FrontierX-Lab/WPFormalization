import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevVariableSaddleDensity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedOuterCoefficient

/-! The first diagonal coefficient of the exact variable saddle density. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory PainleveCauchyActual PainleveKapaevActual
open scoped Topology

/-- Varying the saddle multiplier leaves only the literal saddle contribution on the diagonal. -/
theorem kapaevVariableMixedResidualDensity_diagonal_coefficient_sub {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (σ τ : ℂ) (DPos DNeg : Mat2) :
    kapaevMixedCorrectionMatrixCoefficient a ρ (kapaevVariableMixedResidualDensity h σ DPos DNeg)
        0 0 -
      kapaevMixedCorrectionMatrixCoefficient a ρ (kapaevVariableMixedResidualDensity h τ DPos DNeg)
        0 0 = actualSaddleP1 a (σ - τ) 0 0 := by
  let f := kapaevVariableMixedResidualDensity h σ DPos DNeg 0 0
  let g := kapaevVariableMixedResidualDensity h τ DPos DNeg 0 0
  change kapaevMixedPhysicalCauchyCoefficient a ρ f - kapaevMixedPhysicalCauchyCoefficient a ρ g = _
  rw [kapaevMixedPhysicalCauchyCoefficient_sub_of_same_turning h (f := f) (g := g) rfl]
  have hIntegral :
      (∫ q : ℝ, (saddleContourDeriv a q * kapaevSaddleHalfPhase a q) * (f.2 q - g.2 q)) =
        ((σ - τ) / 2) * actualSaddleIntegral a := by
    rw [actualSaddleIntegral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [kapaevVariableSaddleResidualDensity_ae h.large σ 0 0,
      kapaevVariableSaddleResidualDensity_ae h.large τ 0 0] with q hσ hτ
    change (saddleContourDeriv a q * kapaevSaddleHalfPhase a q) *
      (kapaevVariableSaddleResidualDensity h.large σ 0 0 q -
        kapaevVariableSaddleResidualDensity h.large τ 0 0 q) = _
    rw [hσ, hτ, actualSaddleIntegrand, (saddleContour_hasDerivAt a q).deriv]
    unfold kapaevVariableSaddleResidualEntry
    have hEntry : kapaevVariableSaddleMatrix a q 0 0 = 1 := rfl
    rw [hEntry, mul_one, mul_one]
    calc
      _ = ((σ - τ) / 2) * kapaevSaddleHalfPhase a q ^ 2 * saddleContourDeriv a q := by ring
      _ = _ := by rw [kapaevSaddleHalfPhase_sq, saddleJumpExponential, mul_assoc]
  rw [hIntegral, actualSaddleP1_diagonal]
  unfold cauchyFactor
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne', I_ne_zero] <;> ring

/-- The exact variable density has the original diagonal leading constant for two multipliers. -/
theorem kapaevVariableMixedResidualDensity_diagonal_leading {ρ : ℝ} (σ τ : ℂ)
    (DPos DNeg : Mat2)
    (wa : ℝ → KapaevMixedMatrixDensity) (wb : ℝ → KapaevMixedMatrixDensity)
    (hw : ∀ᶠ a : ℝ in atTop, ∃ ha : KapaevMixedContourScale a ρ,
      wa a = kapaevVariableMixedResidualDensity ha σ DPos DNeg ∧
      wb a = kapaevVariableMixedResidualDensity ha τ DPos DNeg) :
    Tendsto (fun a : ℝ => (Real.rpow a (1 / 4 : ℝ) : ℂ) *
      exp (-2 * kapaevG a a) *
        (kapaevMixedCorrectionMatrixCoefficient a ρ (wa a) 0 0 -
          kapaevMixedCorrectionMatrixCoefficient a ρ (wb a) 0 0)) atTop
      (𝓝 ((σ - τ) / (4 * (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) *
        (Real.rpow 3 (1 / 4 : ℝ) : ℂ)))) := by
  refine (actualSaddleP1_leading (σ - τ)).congr' ?_
  filter_upwards [hw] with a ha
  obtain ⟨hScale, hwa, hwb⟩ := ha
  rw [hwa, hwb, kapaevVariableMixedResidualDensity_diagonal_coefficient_sub hScale]

end WP.Analysis.PainleveKapaevSaddleActual
