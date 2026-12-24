import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentCorrection

/-! The exact residuals on the full straight contour reach the small-norm regime. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set PainleveCauchyActual PainleveKapaevActual
open scoped NNReal

/-- At large deformation scale all five original jumps satisfy a common small-norm bound. -/
theorem eventually_kapaevFiveComponentResidualDensity_small {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (σ : ℂ) :
    ∀ᶠ a : ℝ in atTop, ∃ h : KapaevMixedContourScale a ρ, ∃ q : ℝ≥0,
      kapaevFiveComponentBound ρ * (2 * (q : ℝ)) < 1 ∧
        ∀ i j, KapaevFiveComponentJumpBound (kapaevFiveComponentResidualDensity h σ i j) q := by
  let D := kapaevExteriorStokesResidual I
  obtain ⟨C, _, hC⟩ := exists_norm_kapaevStraightCircleResidualEntry_le
  obtain ⟨E, hE, hExt⟩ := exists_norm_kapaevExteriorResidualEntry_le 0 D
  let M := kapaevFiveComponentBound ρ
  have hM : 0 ≤ M := kapaevFiveComponentBound_nonneg hρ
  let Q : ℝ := (4 * (1 + M))⁻¹
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  let q : ℝ≥0 := ⟨Q, hQ.le⟩
  have hSmall : M * (2 * (q : ℝ)) < 1 := by
    change M * (2 * Q) < 1
    dsimp only [Q]
    rw [← div_eq_mul_inv 2, ← mul_div_assoc]
    exact (div_lt_iff₀ (by positivity : 0 < 4 * (1 + M))).mpr (by nlinarith only [hM])
  let S := 9 * (‖σ‖ + ‖σ - I‖)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 / ρ),
    eventually_ge_atTop (C / (Q * ρ)), eventually_ge_atTop (E / Q),
    eventually_ge_atTop (S / Q), eventually_ge_atTop ((75 / 32 : ℝ) / Q)]
    with a ha haρ haC haE haS haP
  have hscale : KapaevMixedContourScale a ρ := ⟨ha, hρ, hρ₁, (div_le_iff₀ hρ).mp haρ⟩
  have hA := hscale.positiveScale
  have hDiv (B : ℝ) (hB : B / Q ≤ a) : B / a ≤ (q : ℝ) := by
    change B / a ≤ Q
    exact (div_le_iff₀ hA).mpr (by simpa only [mul_comm] using (div_le_iff₀ hQ).mp hB)
  have hCircle : C / (a * ρ) ≤ (q : ℝ) := by
    change C / (a * ρ) ≤ Q
    exact (div_le_iff₀ (mul_pos hA hρ)).mpr (by
      have h := (div_le_iff₀ (mul_pos hQ hρ)).mp haC
      nlinarith only [h])
  refine ⟨hscale, q, hSmall, fun i j => ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩⟩
  · filter_upwards [kapaevStraightCircleResidualDensity_ae hscale i j, hC hscale i j] with θ hθ hB
    change ‖kapaevStraightCircleResidualDensity hscale i j θ‖ ≤ q
    rw [hθ]
    exact hB.trans hCircle
  · exact (exteriorResidual_inverse_scale_bound hscale (ε := 1) (by norm_num) 0 D hE
      (hExt ha (by norm_num) hρ hscale.physicalRadius) i j).mono
        fun _ hB => hB.trans (hDiv E haE)
  · exact (exteriorResidual_inverse_scale_bound hscale (ε := -1) (by norm_num) 0 D hE
      (hExt ha (by norm_num) hρ hscale.physicalRadius) i j).mono
        fun _ hB => hB.trans (hDiv E haE)
  · exact (norm_kapaevSplitSaddleResidualDensity_le ha σ i j).mono
      fun _ hB => hB.trans (hDiv S haS)
  · filter_upwards [kapaevPositiveAiryTailResidualDensity_ae hscale i j,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := 0) (b := 3 - ρ))]
      with s hs hS
    change ‖kapaevPositiveAiryTailResidualDensity hscale i j s‖ ≤ q
    rw [hs]
    exact (norm_kapaevPositiveAiryTailResidualEntry_le hscale i j hS).trans (hDiv _ haP)

/-- The exact straight residuals give the unique full-contour correction at large scale. -/
theorem eventually_existsUnique_kapaevFiveComponentCorrection {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (σ : ℂ) :
    ∀ᶠ a : ℝ in atTop, ∃ h : KapaevMixedContourScale a ρ, ∃ q : ℝ≥0,
      ∃ hw : ∀ i j, KapaevFiveComponentJumpBound (kapaevFiveComponentResidualDensity h σ i j) q,
        let w := kapaevFiveComponentResidualDensity h σ
        ∃! u : KapaevFiveComponentMatrixDensity ρ,
          u = kapaevFiveComponentMatrixBoundary h false (w + mulKapaevFiveComponentJump u w hw) ∧
            ‖u‖ ≤ kapaevFiveComponentBound ρ * ‖w‖ / (1 - kapaevFiveComponentBound ρ * (2 * (q : ℝ))) := by
  filter_upwards [eventually_kapaevFiveComponentResidualDensity_small hρ hρ₁ σ] with a ha
  obtain ⟨h, q, hSmall, hw⟩ := ha
  exact ⟨h, q, hw, existsUnique_kapaevFiveComponentMatrixCorrection h _ hw hSmall⟩

end WP.Analysis.PainleveKapaevSaddleActual
