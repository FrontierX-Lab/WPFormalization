import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevStraightCircleDensity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevVariableSaddleCorrection

/-! The mixed small-norm problem with the straight Airy rays and the literal saddle jump. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory PainleveKapaevActual
open scoped NNReal

/-- The inverse straight circle, both outward left jumps, and the variable saddle in original L². -/
def kapaevStraightMixedResidualDensity {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (σ : ℂ) : KapaevMixedMatrixDensity := fun i j =>
  let D := kapaevExteriorStokesResidual I
  let w := kapaevVariableMixedResidualDensity h σ D D i j
  ((kapaevStraightCircleResidualDensity h i j, w.1.2), w.2)

/-- Restoring the half phase on the saddle gives the literal variable physical jump. -/
theorem kapaevStraightMixedResidualDensity_saddle_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (σ : ℂ) (i j : Fin 2) :
    ∀ᵐ q ∂(volume : Measure ℝ),
      (kapaevMixedPhysicalDensity h (kapaevStraightMixedResidualDensity h σ i j)).2 q =
        (σ / 2 * kapaevVariableSaddleMatrix a q i j) * saddleJumpExponential a q :=
  kapaevVariableMixedResidualDensity_saddle_restore_ae h σ
    (kapaevExteriorStokesResidual I) (kapaevExteriorStokesResidual I) i j

/-- The straight mixed jump satisfies the full correction smallness condition. -/
theorem eventually_kapaevStraightMixedResidualDensity_small {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (σ : ℂ) :
    ∀ᶠ a : ℝ in atTop, ∃ h : KapaevMixedContourScale a ρ, ∃ q : ℝ≥0,
      kapaevMixedCauchyBound ρ * (2 * (q : ℝ)) < 1 ∧
        ∀ i j, KapaevMixedJumpBound (kapaevStraightMixedResidualDensity h σ i j) q := by
  obtain ⟨C, _, hC⟩ := exists_norm_kapaevStraightCircleResidualEntry_le
  let D := kapaevExteriorStokesResidual I
  let M := kapaevMixedCauchyBound ρ
  have hM : 0 ≤ M := kapaevMixedCauchyBound_nonneg hρ
  let Q : ℝ := (4 * (1 + M))⁻¹
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  let q₀ : ℝ≥0 := ⟨Q, hQ.le⟩
  have hSmall : M * (2 * (q₀ : ℝ)) < 1 := by
    change M * (2 * Q) < 1
    dsimp only [Q]
    rw [← div_eq_mul_inv 2, ← mul_div_assoc]
    exact (div_lt_iff₀ (by positivity : 0 < 4 * (1 + M))).mpr (by nlinarith only [hM])
  filter_upwards [eventually_kapaevVariableMixedResidualDensity_small hρ hρ₁ σ D D,
    eventually_ge_atTop (C / (Q * ρ))] with a ha hA
  obtain ⟨h, q, hq, hw⟩ := ha
  have hCircle : C / (a * ρ) ≤ Q := by
    apply (div_le_iff₀ (mul_pos h.positiveScale hρ)).mpr
    have hh := (div_le_iff₀ (mul_pos hQ hρ)).mp hA
    nlinarith only [hh]
  let b := max q₀ q
  have hB : M * (2 * (b : ℝ)) < 1 := by
    dsimp only [b]
    rcases le_total q₀ q with h₀ | h₀
    · simpa only [max_eq_right h₀] using hq
    · simpa only [max_eq_left h₀] using hSmall
  have hQb : (q₀ : ℝ) ≤ b := NNReal.coe_le_coe.mpr (le_max_left q₀ q)
  have hqb : (q : ℝ) ≤ b := NNReal.coe_le_coe.mpr (le_max_right q₀ q)
  refine ⟨h, b, hB, fun i j => ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · filter_upwards [kapaevStraightCircleResidualDensity_ae h i j, hC h i j] with θ hθ hθB
    change ‖kapaevStraightCircleResidualDensity h i j θ‖ ≤ b
    rw [hθ]
    exact (hθB.trans hCircle).trans hQb
  · exact (hw i j).turning.positive.mono fun _ h => h.trans hqb
  · exact (hw i j).turning.negative.mono fun _ h => h.trans hqb
  · exact (hw i j).saddle.mono fun _ h => h.trans hqb

/-- The mixed problem with the exact straight residuals has its unique normalized correction density. -/
theorem eventually_existsUnique_kapaevStraightMixedCorrection {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (σ : ℂ) :
    ∀ᶠ a : ℝ in atTop, ∃ h : KapaevMixedContourScale a ρ, ∃ q : ℝ≥0,
      ∃ hw : ∀ i j, KapaevMixedJumpBound (kapaevStraightMixedResidualDensity h σ i j) q,
        let w := kapaevStraightMixedResidualDensity h σ
        ∃! u : KapaevMixedMatrixDensity,
          u = kapaevMixedMatrixBoundary h false (w + mulKapaevMixedMatrixJump u w hw) ∧
            ‖u‖ ≤ kapaevMixedCauchyBound ρ * ‖w‖ /
              (1 - kapaevMixedCauchyBound ρ * (2 * (q : ℝ))) := by
  filter_upwards [eventually_kapaevStraightMixedResidualDensity_small hρ hρ₁ σ] with a ha
  obtain ⟨h, q, hq, hw⟩ := ha
  exact ⟨h, q, hw, existsUnique_kapaevMixedMatrixCorrection h _ hw hq⟩

end WP.Analysis.PainleveKapaevSaddleActual
