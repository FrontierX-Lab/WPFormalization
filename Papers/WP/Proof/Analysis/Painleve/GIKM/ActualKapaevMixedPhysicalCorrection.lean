import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedMatrixCorrection
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevCircleJumpDensity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleResidualDensity

/-! The physical circle, exterior and saddle jumps satisfy the complete correction equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set PainleveKapaevActual
open scoped NNReal Matrix.Norms.Elementwise

/-- The original physical residuals with the stated fixed saddle and exterior matrices. -/
def kapaevActualMixedResidualDensity {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (σ : ℂ) (DPos DNeg : Mat2) : KapaevMixedMatrixDensity := fun i j =>
  ((kapaevCircleResidualDensity h σ i j,
    kapaevExteriorResidualDensity h.large (ε := 1) (by norm_num)
      h.positiveRadius h.physicalRadius σ DPos i j,
    kapaevExteriorResidualDensity h.large (ε := -1) (by norm_num)
      h.positiveRadius h.physicalRadius σ DNeg i j),
    kapaevSaddleResidualDensity h.positiveScale σ i j)

lemma exteriorResidual_inverse_scale_bound {a ε ρ C : ℝ}
    (h : KapaevMixedContourScale a ρ) (he : ε ^ 2 = 1) (σ : ℂ) (D : Mat2) (hC : 0 ≤ C)
    (hE : ∀ (i j : Fin 2), ∀ s > 0,
      ‖kapaevExteriorResidualEntry a ε ρ σ D i j s‖ ≤
        C * Real.exp (-4 * a) * Real.exp (-(1 / 5 : ℝ) * s)) (i j : Fin 2) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      ‖kapaevExteriorResidualDensity h.large he h.positiveRadius h.physicalRadius σ D i j s‖ ≤ C / a := by
  have ha := h.positiveScale
  have hEx : a ≤ Real.exp (4 * a) :=
    (by linarith only [ha] : a ≤ 4 * a + 1).trans (Real.add_one_le_exp _)
  have hIn : Real.exp (-4 * a) ≤ a⁻¹ := by
    rw [neg_mul, Real.exp_neg]
    exact inv_anti₀ ha hEx
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi,
    kapaevExteriorResidualDensity_ae h.large he h.positiveRadius h.physicalRadius σ D i j] with s hs hf
  have hs₀ : 0 < s := hs
  rw [hf]
  calc
    _ ≤ C * Real.exp (-4 * a) * Real.exp (-(1 / 5 : ℝ) * s) := hE i j s hs₀
    _ ≤ C * Real.exp (-4 * a) := mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith only [hs₀]))
    _ ≤ _ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hIn hC

private lemma saddleResidual_inverse_scale_bound {a : ℝ} (ha : 1 ≤ a) (σ : ℂ) (i j : Fin 2) :
    ∀ᵐ q ∂(volume : Measure ℝ), ‖kapaevSaddleResidualDensity (zero_lt_one.trans_le ha) σ i j q‖ ≤
      (3 * ‖σ‖ / 2) / a := by
  have ha₀ := zero_lt_one.trans_le ha
  have hS : a ^ 2 ≤ saddleScale a := by
    unfold saddleScale
    exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_sqrt.mpr (by linarith only [ha]))
  have hExp : a ^ 2 ≤ Real.exp ((24 / 5 : ℝ) * saddleScale a) :=
    (by linarith only [hS, saddleScale_pos ha₀] : a ^ 2 ≤ (24 / 5 : ℝ) * saddleScale a + 1).trans
      (Real.add_one_le_exp _)
  have hInv : Real.exp (-(24 / 5 : ℝ) * saddleScale a) ≤ (a ^ 2)⁻¹ := by
    rw [neg_mul, Real.exp_neg]
    exact inv_anti₀ (sq_pos_of_pos ha₀) hExp
  filter_upwards [norm_kapaevSaddleResidualDensity_le ha₀ σ i j] with q hq
  exact hq.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (norm_saddleModelMatrix_le ha) (by positivity))
    hInv (Real.exp_pos _).le (by positivity)).trans_eq (by field_simp [ha₀.ne']))

/-- Fixed original residual matrix data eventually satisfy the full mixed-contour norm condition. -/
theorem eventually_actualMixedResidualDensity_small {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (σ : ℂ) (DPos DNeg : Mat2) :
    ∀ᶠ a : ℝ in atTop, ∃ h : KapaevMixedContourScale a ρ, ∃ q : ℝ≥0,
      kapaevMixedCauchyBound ρ * (2 * (q : ℝ)) < 1 ∧
        ∀ i j, KapaevMixedJumpBound (kapaevActualMixedResidualDensity h σ DPos DNeg i j) q := by
  obtain ⟨C, _, hC⟩ := exists_norm_kapaevCircleResidualEntry_le σ
  obtain ⟨CP, hCP, hP⟩ := exists_norm_kapaevExteriorResidualEntry_le σ DPos
  obtain ⟨CN, hCN, hN⟩ := exists_norm_kapaevExteriorResidualEntry_le σ DNeg
  let M := kapaevMixedCauchyBound ρ
  have hM : 0 ≤ M := kapaevMixedCauchyBound_nonneg hρ
  let Q : ℝ := (4 * (1 + M))⁻¹
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  let q : ℝ≥0 := ⟨Q, hQ.le⟩
  have hS : M * (2 * Q) < 1 := by
    dsimp only [Q]
    rw [← div_eq_mul_inv 2, ← mul_div_assoc]
    have hd : 0 < 4 * (1 + M) := by positivity
    apply (div_lt_iff₀ hd).mpr
    nlinarith only [hM]
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 / ρ),
    eventually_ge_atTop (C / (Q * ρ)), eventually_ge_atTop (CP / Q),
    eventually_ge_atTop (CN / Q), eventually_ge_atTop ((3 * ‖σ‖ / 2) / Q)]
    with a ha haρ haC haP haN haS
  have ha₀ := zero_lt_one.trans_le ha
  have hRadius := (div_le_iff₀ hρ).mp haρ
  let h : KapaevMixedContourScale a ρ := ⟨ha, hρ, hρ₁, hRadius⟩
  refine ⟨h, q, hS, fun i j => ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · have hC' : C / (a * ρ) ≤ Q := by
      apply (div_le_iff₀ (mul_pos ha₀ hρ)).mpr
      have hh := (div_le_iff₀ (mul_pos hQ hρ)).mp haC
      nlinarith only [hh]
    filter_upwards [kapaevCircleResidualDensity_ae h σ i j, hC h i j] with θ hθ hBound
    change ‖kapaevCircleResidualDensity h σ i j θ‖ ≤ Q
    rw [hθ]
    exact hBound.trans hC'
  · have hP' : CP / a ≤ Q := (div_le_iff₀ ha₀).mpr (by
      have hh := (div_le_iff₀ hQ).mp haP
      linarith only [hh])
    exact (exteriorResidual_inverse_scale_bound h (ε := 1) (by norm_num) σ DPos hCP
      (hP ha (by norm_num) hρ hRadius) i j).mono fun _ hb => hb.trans hP'
  · have hN' : CN / a ≤ Q := (div_le_iff₀ ha₀).mpr (by
      have hh := (div_le_iff₀ hQ).mp haN
      linarith only [hh])
    exact (exteriorResidual_inverse_scale_bound h (ε := -1) (by norm_num) σ DNeg hCN
      (hN ha (by norm_num) hρ hRadius) i j).mono fun _ hb => hb.trans hN'
  · have hS' : (3 * ‖σ‖ / 2) / a ≤ Q := (div_le_iff₀ ha₀).mpr (by
      have hh := (div_le_iff₀ hQ).mp haS
      linarith only [hh])
    exact (saddleResidual_inverse_scale_bound ha σ i j).mono fun _ hb => hb.trans hS'

/-- The unique mixed correction for the literal physical jump data exists at every sufficiently
large deformation parameter. -/
theorem eventually_existsUnique_kapaevActualMixedPhysicalCorrection {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (σ : ℂ) (DPos DNeg : Mat2) :
    ∀ᶠ a : ℝ in atTop, ∃ h : KapaevMixedContourScale a ρ, ∃ q : ℝ≥0,
      ∃ hw : ∀ i j, KapaevMixedJumpBound (kapaevActualMixedResidualDensity h σ DPos DNeg i j) q,
        let w := kapaevActualMixedResidualDensity h σ DPos DNeg
        ∃! u : KapaevMixedMatrixDensity,
          u = kapaevMixedMatrixBoundary h false (w + mulKapaevMixedMatrixJump u w hw) ∧
          ‖u‖ ≤ kapaevMixedCauchyBound ρ * ‖w‖ / (1 - kapaevMixedCauchyBound ρ * (2 * (q : ℝ))) := by
  filter_upwards [eventually_actualMixedResidualDensity_small hρ hρ₁ σ DPos DNeg] with a ha
  obtain ⟨h, q, hSmall, hw⟩ := ha
  exact ⟨h, q, hw, existsUnique_kapaevMixedMatrixCorrection h _ hw hSmall⟩

end WP.Analysis.PainleveKapaevSaddleActual
