import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleExactModeInverse
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCyclicFrameLimits

/-! The exact shifted mode frame reads the original recessive normalization at spectral infinity. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveKapaevActual PainleveInfinityActual
open PainleveSpectralConeActual PainleveVerticalActual PainleveLowerActual
open scoped Topology Matrix.Norms.Elementwise

private theorem continuous_mat2_adjugate : Continuous (fun M : Mat2 => M.adjugate) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> fun_prop

private theorem tendsto_shiftedInverse_mul_unshifted (a : ℝ) {φ : ℝ}
    (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    Tendsto (fun t : ℝ => let z := spectralConeRay (t ^ 2) φ
      branchGaugeInv (z + 2 * (a : ℂ)) * branchGauge z) atTop (𝓝 1) := by
  let Z (t : ℝ) := spectralConeRay (t ^ 2) φ
  let U (t : ℝ) := Z t + 2 * (a : ℂ)
  let L (t : ℝ) := branchGaugeInv (Z t) * branchGauge (U t)
  let R (t : ℝ) := branchGaugeInv (U t) * branchGauge (Z t)
  have hZ : Tendsto (fun t => ‖Z t‖) atTop atTop := by
    simpa only [Z, spectralConeRay_norm (sq_nonneg _)] using
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0) : Tendsto (fun t : ℝ => t ^ 2) atTop atTop)
  have hL : Tendsto L atTop (𝓝 1) := tendsto_kapaevShiftedGauge_relative a hφ
  have h := continuous_mat2_adjugate.continuousAt.tendsto.comp hL
  rw [Matrix.adjugate_one] at h
  apply h.congr'
  filter_upwards [hZ.eventually_gt_atTop (‖2 * (a : ℂ)‖ + 1)] with t ht
  have hz : Z t ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < ‖2 * (a : ℂ)‖ + 1).trans ht)
  have hu : U t ≠ 0 := by
    intro hU
    have hc : Z t = -(2 * (a : ℂ)) := eq_neg_of_add_eq_zero_left hU
    rw [hc, norm_neg] at ht
    linarith
  change (L t).adjugate = R t
  have hDetInv : (branchGaugeInv (Z t)).det = -1 := by
    have hh := congrArg Matrix.det (branchGauge_inverse hz).1
    rw [Matrix.det_mul, branchGauge_det hz, Matrix.det_one, mul_neg_one] at hh
    linear_combination -hh
  have hDet : (L t).det = 1 := by
    dsimp only [L]
    rw [Matrix.det_mul, hDetInv, branchGauge_det hu]
    norm_num
  have hMul : R t * L t = 1 := by
    unfold R L
    rw [mul_assoc, ← mul_assoc (branchGauge (Z t)), (branchGauge_inverse hz).2, one_mul,
      (branchGauge_inverse hu).1]
  calc
    _ = (R t * L t) * (L t).adjugate := by rw [hMul, one_mul]
    _ = _ := by rw [mul_assoc, Matrix.mul_adjugate, hDet, one_smul, mul_one]

/-- The exact inverse modes agree asymptotically with the original principal infinity gauge. -/
theorem tendsto_actualSaddleSpectralModeFrameInv_mul_gauge (k : ℤ) (a : ℝ) {φ : ℝ}
    (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    Tendsto (fun t : ℝ => let z := spectralConeRay (t ^ 2) φ
      actualSaddleSpectralModeFrameInv k a z * branchGauge z) atTop (𝓝 1) := by
  let Z (t : ℝ) := spectralConeRay (t ^ 2) φ
  let U (t : ℝ) := Z t + 2 * (a : ℂ)
  let p := fun t => saddleExactModeRelativeScale k a (Z t)
  let s := fun t => saddleExactModeRelativeShear k a (Z t)
  have hZ : Tendsto (fun t => ‖Z t‖) atTop atTop := by
    simpa only [Z, spectralConeRay_norm (sq_nonneg _)] using
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0) : Tendsto (fun t : ℝ => t ^ 2) atTop atTop)
  have hU : Tendsto (fun t => ‖U t‖) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hZ.eventually_ge_atTop (b + ‖2 * (a : ℂ)‖)] with t ht
    have h := norm_sub_norm_le (Z t) (-(2 * (a : ℂ)))
    rw [norm_neg, sub_neg_eq_add] at h
    exact (by linarith only [h, ht] : b ≤ ‖U t‖)
  have hP := tendsto_saddleExactModeRelativeScale_of_norm_atTop k a hZ
  have hS := tendsto_saddleExactModeRelativeShear_of_norm_atTop k a hZ
  have hI := hP.inv₀ (show (1 : ℂ) ≠ 0 by norm_num)
  rw [inv_one] at hI
  have hRoot := tendsto_branchRoot_inverse_of_tendsto_norm hU
  let J (t : ℝ) : Mat2 := !![(p t)⁻¹, (-(p t)⁻¹ * s t) / branchRoot (U t); 0, 1]
  have hJ : Tendsto J atTop (𝓝 (1 : Mat2)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases i <;> fin_cases j
    · change Tendsto (fun t => (p t)⁻¹) atTop (𝓝 1)
      exact hI
    · change Tendsto (fun t => (-(p t)⁻¹ * s t) / branchRoot (U t)) atTop (𝓝 0)
      simpa only [div_eq_mul_inv, mul_zero] using (hI.neg.mul hS).mul hRoot
    · change Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0)
      exact tendsto_const_nhds
    · change Tendsto (fun _ : ℝ => (1 : ℂ)) atTop (𝓝 1)
      exact tendsto_const_nhds
  have hT := (hJ.const_mul infinityUnit).mul_const infinityUnit
  rw [mul_one, infinityUnit_mul_self] at hT
  have hAll := hT.mul (tendsto_shiftedInverse_mul_unshifted a hφ)
  rw [one_mul] at hAll
  apply hAll.congr'
  filter_upwards [hU.eventually_gt_atTop 0] with t ht
  have hu := norm_pos_iff.mp ht
  have hG := branchGaugeInv_mul_exactModeRelativeInv_mul_branchGauge k a hu
  change (infinityUnit * J t * infinityUnit) * (branchGaugeInv (U t) * branchGauge (Z t)) = _
  rw [← hG]
  change (branchGaugeInv (U t) * saddleExactModeRelativeGaugeInv k a (Z t) * branchGauge (U t)) *
    (branchGaugeInv (U t) * branchGauge (Z t)) =
    (branchGaugeInv (U t) * saddleExactModeRelativeGaugeInv k a (Z t)) * branchGauge (Z t)
  rw [mul_assoc, ← mul_assoc (branchGauge (U t)), (branchGauge_inverse hu).2, one_mul]

/-- On either original normalization cone the exact modes leave the ordered limit equal to one. -/
theorem tendsto_actualSaddleExactModes_normalization (k : ℤ) {a φ : ℝ}
    (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet k)
    (hφ : φ ∈ Ioo 0 (2 * Real.pi / 5)) :
    (∀ σ : Bool, let ψ := if σ then φ else -φ
    let F := if σ then actualEntireMatrix k (-6 * (a : ℂ) ^ 2)
      else actualLowerEntireMatrix k (-6 * (a : ℂ) ^ 2)
    Tendsto (fun t : ℝ => let z := spectralConeRay (t ^ 2) ψ
      actualSaddleSpectralModeFrameInv k a z * F z * phaseDiagonal (-kapaevG a z)) atTop (𝓝 1)) := by
  intro σ
  let x := -6 * (a : ℂ) ^ 2
  let ψ := if σ then φ else -φ
  let F := if σ then actualEntireMatrix k x else actualLowerEntireMatrix k x
  let Z (t : ℝ) := spectralConeRay (t ^ 2) ψ
  have hψ : ψ ∈ Ioo (-Real.pi) Real.pi := by
    cases σ <;> dsimp [ψ] <;> constructor <;> linarith [hφ.1, hφ.2, Real.pi_pos]
  have hR := tendsto_actualSaddleSpectralModeFrameInv_mul_gauge k a hψ
  have hN : Tendsto (fun t : ℝ => branchGaugeInv (Z t) * F (Z t) *
      phaseDiagonal (-infinityTheta x (Z t))) atTop (𝓝 1) := by
    have h := actual_spectral_identity_limits k hx hφ
    have hPow : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
    cases σ
    · exact h.2.comp hPow
    · exact h.1.comp hPow
  have hD := (kapaevG_sub_infinityTheta_spectralRay_tendsto a hψ).neg
  rw [neg_zero] at hD
  have hP := (phaseDiagonal_hasDerivAt 0).continuousAt.tendsto.comp hD
  have hOne : phaseDiagonal (0 : ℂ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseDiagonal]
  rw [hOne] at hP
  have h := (hR.mul hN).mul hP
  rw [mul_one, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hz : Z t ≠ 0 := norm_pos_iff.mp (by
    change 0 < ‖spectralConeRay (t ^ 2) ψ‖
    rw [spectralConeRay_norm (sq_nonneg _)]
    positivity)
  let A := actualSaddleSpectralModeFrameInv k a (Z t)
  let G := branchGauge (Z t)
  let Gi := branchGaugeInv (Z t)
  let H := F (Z t)
  let p := -infinityTheta x (Z t)
  let q := -(kapaevG a (Z t) - infinityTheta x (Z t))
  change ((A * G) * (Gi * H * phaseDiagonal p)) * phaseDiagonal q =
    A * H * phaseDiagonal (-kapaevG a (Z t))
  calc
    _ = (A * (G * Gi)) * H * (phaseDiagonal p * phaseDiagonal q) := by simp only [mul_assoc]
    _ = _ := by
      have hAdd : phaseDiagonal p * phaseDiagonal q = phaseDiagonal (p + q) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [phaseDiagonal, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_add, mul_comm]
      rw [show G * Gi = 1 from (branchGauge_inverse hz).2, mul_one, hAdd]
      congr 1
      dsimp only [p, q]
      ring

end WP.Analysis.PainleveKapaevSaddleActual
