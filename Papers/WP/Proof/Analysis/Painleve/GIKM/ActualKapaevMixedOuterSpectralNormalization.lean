import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedOuterCoefficient
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevShiftedSpectralMatching
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevGaugeScaledError

/-! Normalization of the original corrected outer frame in the actual unshifted Lax gauge. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory PainleveCauchyActual PainleveInfinityActual
open PainleveKapaevActual PainleveSpectralConeActual PainleveVerticalActual
open scoped Topology Matrix.Norms.Elementwise

private lemma tendsto_spectralRay_norm (θ : ℝ) :
    Tendsto (fun t : ℝ => ‖spectralConeRay (t ^ 2) θ‖) atTop atTop := by
  simpa only [spectralConeRay_norm (sq_nonneg _)] using
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0) : Tendsto (fun t : ℝ => t ^ 2) atTop atTop)

private lemma tendsto_saddleCauchy_spectralRay_coefficient {a θ : ℝ}
    (ha : 0 < a) (hθ : ‖exp (I * (θ : ℂ)) + 1‖ ≤ 1 / 8) :
    Tendsto (fun t : ℝ =>
      let z := spectralConeRay (t ^ 2) θ
      z * actualSaddleCauchy a z) atTop (𝓝 (-actualSaddleIntegral a)) := by
  let φ := fun t : ℝ => spectralConeRay (t ^ 2) θ
  let L := map φ atTop
  let : L.IsCountablyGenerated := inferInstanceAs ((map φ atTop).IsCountablyGenerated)
  have hInf : Tendsto (fun z : ℂ => ‖z‖) L atTop := by
    unfold L φ
    rw [Filter.Tendsto, Filter.map_map]
    exact tendsto_spectralRay_norm θ
  have hdir : (exp (I * (θ : ℂ))).re + 1 ≤ 1 / 8 := by
    simpa only [add_re, one_re] using
      (re_le_norm (exp (I * (θ : ℂ)) + 1)).trans hθ
  have hSep : ∀ᶠ z in L, ∀ᵐ q ∂(volume : Measure ℝ), (1 / 8 : ℝ) * ‖z‖ ≤
      ‖saddleContour a q - z‖ := by
    apply eventually_map.mpr
    apply Eventually.of_forall
    intro t
    apply ae_of_all
    intro q
    have hq := re_le_norm (saddleContour a q - spectralConeRay (t ^ 2) θ)
    rw [sub_re, spectralConeRay, re_ofReal_mul] at hq
    have hDir := mul_le_mul_of_nonneg_left hdir (sq_nonneg t)
    change (1 / 8 : ℝ) * ‖spectralConeRay (t ^ 2) θ‖ ≤
      ‖saddleContour a q - ((t ^ 2 : ℝ) : ℂ) * exp (I * (θ : ℂ))‖
    rw [spectralConeRay_norm (sq_nonneg t)]
    nlinarith only [hq, hDir, saddleContour_re_lower ha q, ha, sq_nonneg t]
  have h := tendsto_mul_offContourCauchyIntegral (saddleContour_continuous a).measurable
    (actualSaddleIntegrand_integrable ha) hInf (by norm_num : (0 : ℝ) < 1 / 8) hSep
  exact h.comp (show Tendsto φ atTop L from le_rfl)

private lemma tendsto_saddleModel_spectralRay_coefficient {a θ : ℝ}
    (ha : 0 < a) (σ : ℂ) (hθ : ‖exp (I * (θ : ℂ)) + 1‖ ≤ 1 / 8) :
    Tendsto (fun t : ℝ =>
      let z := spectralConeRay (t ^ 2) θ
      z • (actualSaddleModel a σ z - 1)) atTop (𝓝 (actualSaddleP1 a σ)) := by
  have h := ((tendsto_saddleCauchy_spectralRay_coefficient ha hθ).const_mul
    (σ / ((4 : ℂ) * (Real.pi : ℂ) * I))).smul_const (saddleModelMatrix a)
  convert h using 1
  · funext t
    simp only [actualSaddleModel, add_sub_cancel_left, smul_smul]
    congr 1
    ring
  · dsimp only [actualSaddleP1]
    congr 1
    ring

private lemma tendsto_mixedCorrection_spectralRay_coefficient {a ρ θ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevMixedMatrixDensity)
    (hθ : ‖exp (I * (θ : ℂ)) + 1‖ ≤ 1 / 8) :
    Tendsto (fun t : ℝ =>
      let z := spectralConeRay (t ^ 2) θ
      z • (kapaevMixedCorrectionMatrix a ρ f z - 1)) atTop
      (𝓝 (kapaevMixedCorrectionMatrixCoefficient a ρ f)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, kapaevMixedCorrectionMatrix,
    add_sub_cancel_left, kapaevMixedCorrectionMatrixCoefficient]
  exact tendsto_kapaevMixedPhysicalCauchy_spectralRay_coefficient h (f i j) hθ

private lemma tendsto_originalOuter_spectralRay_coefficient {a ρ θ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevMixedMatrixDensity) (σ : ℂ)
    (hθ : ‖exp (I * (θ : ℂ)) + 1‖ ≤ 1 / 8) :
    Tendsto (fun t : ℝ =>
      let z := spectralConeRay (t ^ 2) θ
      z • (kapaevMixedCorrectionMatrix a ρ f z * actualSaddleModel a σ z - 1)) atTop
      (𝓝 (kapaevMixedCorrectionMatrixCoefficient a ρ f + actualSaddleP1 a σ)) := by
  let z (t : ℝ) := spectralConeRay (t ^ 2) θ
  let P (t : ℝ) := actualSaddleModel a σ (z t)
  have hC := tendsto_mixedCorrection_spectralRay_coefficient h f hθ
  have hP := tendsto_saddleModel_spectralRay_coefficient h.positiveScale σ hθ
  have hNormInv : Tendsto (fun t => (z t)⁻¹) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [z, Function.comp_def, norm_inv] using
      tendsto_inv_atTop_zero.comp (tendsto_spectralRay_norm θ)
  have hd : Tendsto (fun t => P t - 1) atTop (𝓝 0) := by
    have hi := hNormInv.smul hP
    rw [zero_smul] at hi
    apply hi.congr'
    filter_upwards [(tendsto_spectralRay_norm θ).eventually_gt_atTop 0] with t ht
    have hz : z t ≠ 0 := norm_pos_iff.mp ht
    change (z t)⁻¹ • (z t • (P t - 1)) = P t - 1
    rw [smul_smul, inv_mul_cancel₀ hz, one_smul]
  have hP0 : Tendsto P atTop (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using hd.add_const (1 : Mat2)
  have hSum := (hC.mul hP0).add hP
  rw [mul_one] at hSum
  apply hSum.congr
  intro t
  let R := kapaevMixedCorrectionMatrix a ρ f (z t)
  have hSplit : (R - 1) * P t + (P t - 1) = R * P t - 1 := by
    rw [sub_mul, one_mul]
    abel
  change (z t • (R - 1)) * P t + z t • (P t - 1) = z t • (R * P t - 1)
  rw [Matrix.smul_mul, ← smul_add, hSplit]

/-- The actual outer factor has identity normalization in the original
Lax frame on the interior spectral rays adjacent to the negative axis. -/
theorem tendsto_kapaevMixedOuterFrame_originalNormalization {a ρ θ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevMixedMatrixDensity) (σ : ℂ)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) (hNear : ‖exp (I * (θ : ℂ)) + 1‖ ≤ 1 / 8) :
    Tendsto (fun t : ℝ =>
      let z := spectralConeRay (t ^ 2) θ
      branchGaugeInv z *
        (kapaevMixedCorrectionMatrix a ρ f z * actualSaddleModel a σ z) *
        branchGauge (z + 2 * a) * phaseDiagonal (kapaevG a z) *
        phaseDiagonal (-infinityTheta (-6 * (a : ℂ) ^ 2) z)) atTop (𝓝 1) := by
  have hGauge := tendsto_branchGaugeInv_firstCoefficient_conjugate (tendsto_spectralRay_norm θ)
    (tendsto_originalOuter_spectralRay_coefficient h f σ hNear)
  have hBare := tendsto_kapaevShiftedBareFrame_normalized a hθ
  have h := hGauge.mul hBare
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [(tendsto_spectralRay_norm θ).eventually_gt_atTop 0] with t ht
  let z := spectralConeRay (t ^ 2) θ
  let C := kapaevMixedCorrectionMatrix a ρ f z * actualSaddleModel a σ z
  let D := phaseDiagonal (kapaevG a z)
  let E := phaseDiagonal (-infinityTheta (-6 * (a : ℂ) ^ 2) z)
  have hz : z ≠ 0 := norm_pos_iff.mp ht
  have hinv := (branchGauge_inverse hz).2
  change (branchGaugeInv z * C * branchGauge z) *
      (branchGaugeInv z * branchGauge (z + 2 * a) * D * E) =
    branchGaugeInv z * C * branchGauge (z + 2 * a) * D * E
  simp only [mul_assoc]
  rw [← mul_assoc (branchGauge z), hinv, one_mul]

end WP.Analysis.PainleveKapaevSaddleActual
