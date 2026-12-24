import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentSaddleChange
import Papers.WP.Proof.Analysis.Painleve.GIKM.ContourL2IntegralBounds

/-! Uniform L² bounds for the exact five-component residuals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set PainleveKapaevActual PainleveCauchyActual
open scoped ENNReal NNReal Matrix.Norms.Elementwise

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private def exteriorResidualEnvelope (s : ℝ) : ℝ := Real.exp (-(1 / 5 : ℝ) * s)

private lemma exteriorResidualEnvelope_memLp :
    MemLp exteriorResidualEnvelope 2 (volume.restrict (Ioi 0)) := by
  have hM : Continuous exteriorResidualEnvelope := by
    unfold exteriorResidualEnvelope
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mpr
  have hSquare : (fun s : ℝ => ‖exteriorResidualEnvelope s‖ ^ (2 : ℕ)) =
      fun s : ℝ => Real.exp (-(2 / 5 : ℝ) * s) := by
    funext s
    rw [exteriorResidualEnvelope, Real.norm_of_nonneg (Real.exp_pos _).le, pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hSquare]
  exact integrableOn_exp_mul_Ioi (a := (-(2 / 5) : ℝ)) (by norm_num) 0

private lemma real_exp_neg_four_mul_le_inv_sq {a : ℝ} (ha : 0 < a) :
    Real.exp (-4 * a) ≤ (a ^ 2)⁻¹ := by
  have hExp : a ≤ Real.exp (2 * a) :=
    (by linarith only [ha] : a ≤ 2 * a + 1).trans (Real.add_one_le_exp _)
  have h := inv_anti₀ (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hExp 2)
  rw [← Real.exp_nat_mul, ← Real.exp_neg] at h
  convert h using 2
  push_cast
  ring

private lemma norm_kapaevExteriorResidualDensity_inverse_square {a ε ρ C : ℝ}
    (h : KapaevMixedContourScale a ρ) (hε : ε ^ 2 = 1) (hC : 0 ≤ C) (D : Mat2)
    (hPoint : ∀ i j, ∀ s > 0, ‖kapaevExteriorResidualEntry a ε ρ 0 D i j s‖ ≤
      C * Real.exp (-4 * a) * Real.exp (-(1 / 5 : ℝ) * s)) (i j : Fin 2) :
    ‖kapaevExteriorResidualDensity h.large hε h.positiveRadius h.physicalRadius 0 D i j‖ ≤
      (C * lpNorm exteriorResidualEnvelope 2 (volume.restrict (Ioi 0))) / a ^ 2 := by
  let f := kapaevExteriorResidualDensity h.large hε h.positiveRadius h.physicalRadius 0 D i j
  have hBound : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      ‖f s‖ ≤ (C / a ^ 2) * exteriorResidualEnvelope s := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi,
      kapaevExteriorResidualDensity_ae h.large hε h.positiveRadius h.physicalRadius 0 D i j]
      with s hs hValue
    change ‖f s‖ ≤ _
    rw [show f s = _ from hValue]
    exact (hPoint i j s hs).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (real_exp_neg_four_mul_le_inv_sq h.positiveScale) hC).trans_eq
        (div_eq_mul_inv _ _).symm) (Real.exp_pos _).le)
  calc
    ‖f‖ ≤ (C / a ^ 2) * lpNorm exteriorResidualEnvelope 2 (volume.restrict (Ioi 0)) := by
      have hG := exteriorResidualEnvelope_memLp.const_smul (C / a ^ 2)
      rw [Lp.norm_def]
      refine (ENNReal.toReal_mono hG.eLpNorm_ne_top
        (eLpNorm_mono_ae_real (Lp.aestronglyMeasurable f) hBound)).trans_eq ?_
      rw [toReal_eLpNorm, lpNorm_const_smul]
      simp [Real.norm_eq_abs, abs_of_nonneg hC]
    _ = _ := by ring

private lemma norm_kapaevSplitSaddleResidualDensity_le_sum {a : ℝ} (ha : 1 ≤ a)
    (σ : ℂ) (i j : Fin 2) :
    ‖kapaevSplitSaddleResidualDensity ha σ i j‖ ≤
      ‖kapaevVariableSaddleResidualDensity ha (σ - I) i j‖ +
        ‖kapaevVariableSaddleResidualDensity ha σ i j‖ := by
  let f := kapaevVariableSaddleResidualDensity ha (σ - I) i j
  let g := kapaevVariableSaddleResidualDensity ha σ i j
  let z := kapaevSplitSaddleResidualDensity ha σ i j
  have hBound : ∀ᵐ q ∂(volume : Measure ℝ), ‖z q‖ ≤ ‖f q‖ + ‖g q‖ := by
    filter_upwards [kapaevSplitSaddleResidualDensity_ae ha σ i j,
      kapaevVariableSaddleResidualDensity_ae ha (σ - I) i j,
      kapaevVariableSaddleResidualDensity_ae ha σ i j] with q hq hf hg
    change z q = _ at hq
    change f q = _ at hf
    change g q = _ at hg
    rw [hq, hf, hg]
    split
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  have hF := (Lp.memLp f).norm
  have hG := (Lp.memLp g).norm
  have hMem := hF.add hG
  change ‖z‖ ≤ ‖f‖ + ‖g‖
  calc
    _ ≤ lpNorm ((fun x => ‖f x‖) + (fun x => ‖g x‖)) 2 (volume : Measure ℝ) :=
      ENNReal.toReal_mono hMem.eLpNorm_ne_top (eLpNorm_mono_ae_real (Lp.aestronglyMeasurable z) hBound)
    _ ≤ _ := by
      simpa only [lpNorm_norm (Lp.aestronglyMeasurable f), lpNorm_norm (Lp.aestronglyMeasurable g),
        ← toReal_eLpNorm, ← Lp.norm_def] using
          lpNorm_add_le hF (g := fun x => ‖g x‖) (by norm_num : (1 : ℝ≥0∞) ≤ 2)

private lemma saddle_half_phase_le_inv_sq {a : ℝ} (ha : 1 ≤ a) :
    Real.exp (-(24 / 5 : ℝ) * saddleScale a) ≤ (a ^ 2)⁻¹ := by
  have hA := zero_lt_one.trans_le ha
  have hScale : a ≤ saddleScale a := by
    refine (show a ≤ a ^ 2 by nlinarith only [mul_nonneg hA.le (sub_nonneg.mpr ha)]).trans ?_
    unfold saddleScale
    exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_sqrt.mpr (by linarith only [ha]))
  exact (Real.exp_le_exp.mpr (by linarith only [hScale, hA])).trans
    (real_exp_neg_four_mul_le_inv_sq hA)

theorem exists_norm_kapaevFiveComponentResidualDensity_quadratic_le {ρ : ℝ}
    (hρ : 0 < ρ) (σ : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ} (h : KapaevMixedContourScale a ρ),
      ‖kapaevFiveComponentResidualDensity h σ‖ ≤ C / a ^ 2 := by
  let D := kapaevExteriorStokesResidual I
  obtain ⟨R, hR, hSup⟩ := exists_kapaevFiveComponentResidualDensity_quadratic_bound hρ σ
  obtain ⟨E, hE, hExt⟩ := exists_norm_kapaevExteriorResidualEntry_le 0 D
  obtain ⟨S, hS, hSaddle⟩ := exists_norm_kapaevVariableSaddleResidualDensity_gaussian_le
  let qC : ℝ := measureUnivNNReal (AddCircle.haarAddCircle (T := (1 : ℝ))) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * R
  let qE := E * lpNorm exteriorResidualEnvelope 2 (volume.restrict (Ioi 0))
  let qS := S * (‖σ - I‖ + ‖σ‖)
  let qP : ℝ := measureUnivNNReal (kapaevPositiveAiryTailMeasure ρ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * R
  let M := max qC (max qE (max qS qP))
  have hM : 0 ≤ M := (show 0 ≤ qC by dsimp only [qC]; positivity).trans (le_max_left _ _)
  refine ⟨M, hM, ?_⟩
  intro a h
  have hD {d : ℝ} (hd : d ≤ M) : d / a ^ 2 ≤ M / a ^ 2 :=
    div_le_div_of_nonneg_right hd (sq_nonneg _)
  refine (pi_norm_le_iff_of_nonneg (div_nonneg hM (sq_nonneg _))).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (div_nonneg hM (sq_nonneg _))).mpr fun j => ?_
  let w := kapaevFiveComponentResidualDensity h σ i j
  have hW := hSup h i j
  have hC : ‖w.1.1.1‖ ≤ qC / a ^ 2 :=
    (Lp.norm_le_of_ae_bound (div_nonneg hR (sq_nonneg _)) hW.four.turning.circle).trans_eq (by
      dsimp only [qC]; ring)
  have hEP : ‖w.1.1.2.1‖ ≤ qE / a ^ 2 :=
    norm_kapaevExteriorResidualDensity_inverse_square h (ε := 1) (by norm_num) hE D
      (hExt h.large (by norm_num) hρ h.physicalRadius) i j
  have hEN : ‖w.1.1.2.2‖ ≤ qE / a ^ 2 :=
    norm_kapaevExteriorResidualDensity_inverse_square h (ε := -1) (by norm_num) hE D
      (hExt h.large (by norm_num) hρ h.physicalRadius) i j
  have hS' : ‖w.1.2‖ ≤ qS / a ^ 2 := by
    change ‖kapaevSplitSaddleResidualDensity h.large σ i j‖ ≤ _
    refine (norm_kapaevSplitSaddleResidualDensity_le_sum h.large σ i j).trans ?_
    refine (add_le_add (hSaddle h.large (σ - I) i j) (hSaddle h.large σ i j)).trans ?_
    rw [show S * ‖σ - I‖ * Real.exp (-(24 / 5 : ℝ) * saddleScale a) +
      S * ‖σ‖ * Real.exp (-(24 / 5 : ℝ) * saddleScale a) =
        qS * Real.exp (-(24 / 5 : ℝ) * saddleScale a) by dsimp only [qS]; ring, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (saddle_half_phase_le_inv_sq h.large) (by dsimp only [qS]; positivity)
  have hP : ‖w.2‖ ≤ qP / a ^ 2 :=
    (Lp.norm_le_of_ae_bound (div_nonneg hR (sq_nonneg _)) hW.positive).trans_eq (by
      dsimp only [qP]; ring)
  have hE' := hD ((le_max_left qE _).trans (le_max_right qC _))
  exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr
    ⟨hC.trans (hD (le_max_left _ _)), norm_prod_le_iff.mpr ⟨hEP.trans hE', hEN.trans hE'⟩⟩,
    hS'.trans (hD ((le_max_left qS _).trans ((le_max_right qE _).trans (le_max_right qC _))))⟩,
    hP.trans (hD ((le_max_right qS _).trans ((le_max_right qE _).trans (le_max_right qC _))))⟩

end WP.Analysis.PainleveKapaevSaddleActual
