import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevVariableSaddleDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! A uniform L² estimate for the variable saddle density and its differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory
open scoped Matrix.Norms.Elementwise

private def saddleRealGaussian (a : ℝ) (q : ℝ) : ℝ := Real.exp (-(a ^ 2 * q ^ 2))

private lemma saddleRealGaussian_mul_memLp {a : ℝ} (ha : 0 < a) (C : ℝ) :
    MemLp (fun q => C * saddleRealGaussian a q) 2 (volume : Measure ℝ) := by
  have hK : 0 < 2 * a ^ 2 := by positivity
  have hGaussian : MemLp (saddleRealGaussian a) 2 (volume : Measure ℝ) := by
    have hMeas : Continuous (saddleRealGaussian a) := by
      unfold saddleRealGaussian
      fun_prop
    apply (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).mpr
    convert integrable_exp_neg_mul_sq hK using 1
    funext q
    rw [saddleRealGaussian, Real.norm_of_nonneg (Real.exp_pos _).le, pow_two, ← Real.exp_add]
    congr 1
    ring
  exact hGaussian.const_mul C

private lemma lpNorm_saddleRealGaussian_mul {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) :
    lpNorm (fun q => C * saddleRealGaussian a q) 2 (volume : Measure ℝ) =
      C * (Real.sqrt (Real.sqrt (Real.pi / 2)) / Real.sqrt a) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (saddleRealGaussian_mul_memLp ha C).aestronglyMeasurable]
  have hIntegral :
      (∫ q : ℝ, ‖C * saddleRealGaussian a q‖ ^ (2 : ℝ)) =
        C ^ 2 * Real.sqrt (Real.pi / (2 * a ^ 2)) := by
    rw [← integral_gaussian (2 * a ^ 2), ← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro q
    change ‖C * saddleRealGaussian a q‖ ^ (2 : ℝ) =
      C ^ 2 * Real.exp (-(2 * a ^ 2) * q ^ 2)
    rw [Real.rpow_two,
      Real.norm_of_nonneg (by exact mul_nonneg hC (Real.exp_pos _).le),
      mul_pow, saddleRealGaussian, pow_two (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  have hScale : Real.sqrt (Real.pi / (2 * a ^ 2)) =
      Real.sqrt (Real.pi / 2) / a := by
    rw [show Real.pi / (2 * a ^ 2) = (Real.pi / 2) / a ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
  norm_num only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, inv_eq_one_div]
  rw [hIntegral, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC, hScale,
    Real.sqrt_div (by positivity)]

/-- The variable saddle density retains the full half phase in its L² norm. -/
theorem exists_norm_kapaevVariableSaddleResidualDensity_gaussian_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : ℝ} (ha : 1 ≤ a) (σ : ℂ) (i j : Fin 2),
      ‖kapaevVariableSaddleResidualDensity ha σ i j‖ ≤
        K * ‖σ‖ * Real.exp (-(24 / 5 : ℝ) * saddleScale a) := by
  refine ⟨3 * Real.sqrt 3 * Real.sqrt (Real.sqrt (Real.pi / 2)), by positivity, ?_⟩
  intro a ha σ i j
  have ha₀ := zero_lt_one.trans_le ha
  let E := Real.exp (-(24 / 5 : ℝ) * saddleScale a)
  let C := 3 * Real.sqrt (3 * a) * ‖σ‖ * E
  have hC : 0 ≤ C := by dsimp only [C, E]; positivity
  have hPoint (q : ℝ) : ‖kapaevVariableSaddleResidualEntry a σ i j q‖ ≤
      C * saddleRealGaussian a q := by
    have hM := (Matrix.norm_entry_le_entrywise_sup_norm (kapaevVariableSaddleMatrix a q)
      (i := i) (j := j)).trans (norm_kapaevVariableSaddleMatrix_sqrt_le ha q)
    rw [kapaevVariableSaddleResidualEntry, norm_mul, norm_mul, norm_div, Complex.norm_two]
    calc
      _ ≤ (‖σ‖ / 2) * (3 * Real.sqrt (3 * a) * (1 + |q|)) * ‖kapaevSaddleHalfPhase a q‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity)) (norm_nonneg _)
      _ = (‖σ‖ / 2 * (3 * Real.sqrt (3 * a))) * ((1 + |q|) * ‖kapaevSaddleHalfPhase a q‖) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        (norm_kapaevSaddleHalfPhase_one_add_abs_gaussian_le ha q) (by positivity)).trans_eq (by
          dsimp only [C, E, saddleRealGaussian]
          ring)
  rw [Lp.norm_def, eLpNorm_congr_ae (kapaevVariableSaddleResidualDensity_ae ha σ i j)]
  change lpNorm (kapaevVariableSaddleResidualEntry a σ i j) 2 (volume : Measure ℝ) ≤ _
  refine (lpNorm_mono_real (saddleRealGaussian_mul_memLp ha₀ C) hPoint).trans_eq ?_
  rw [lpNorm_saddleRealGaussian_mul ha₀ hC]
  dsimp only [C, E]
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (3 : ℝ))]
  field_simp [(Real.sqrt_pos.mpr ha₀).ne']

/-- The exact variable saddle density depends linearly on the Stokes multiplier. -/
theorem kapaevVariableSaddleResidualDensity_sub {a : ℝ} (ha : 1 ≤ a) (σ τ : ℂ) (i j : Fin 2) :
    kapaevVariableSaddleResidualDensity ha σ i j - kapaevVariableSaddleResidualDensity ha τ i j =
      kapaevVariableSaddleResidualDensity ha (σ - τ) i j := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (kapaevVariableSaddleResidualDensity ha σ i j)
      (kapaevVariableSaddleResidualDensity ha τ i j),
    kapaevVariableSaddleResidualDensity_ae ha σ i j,
    kapaevVariableSaddleResidualDensity_ae ha τ i j,
    kapaevVariableSaddleResidualDensity_ae ha (σ - τ) i j] with q h hσ hτ hΔ
  rw [h, Pi.sub_apply, hσ, hτ, hΔ]
  simp only [kapaevVariableSaddleResidualEntry]
  ring

/-- The oriented saddle line element gains the same Gaussian half phase in L². -/
theorem exists_norm_kapaevSaddleTangentHalfPhase_gaussian_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : ℝ} (ha : 1 ≤ a),
      ‖(kapaevSaddleTangentHalfPhase_memLp ha).toLp _‖ ≤
        K * Real.sqrt a * Real.exp (-(24 / 5 : ℝ) * saddleScale a) := by
  refine ⟨1612 * Real.sqrt (Real.sqrt (Real.pi / 2)), by positivity, ?_⟩
  intro a ha
  have hA := zero_lt_one.trans_le ha
  let E := Real.exp (-(24 / 5 : ℝ) * saddleScale a)
  let C := 1612 * a * E
  have hC : 0 ≤ C := by dsimp only [C, E]; positivity
  have h0 : ‖saddleContourDeriv a 0‖ = 6 * a := by
    rw [saddleContourDeriv_zero, norm_mul, norm_I, mul_one,
      show (-6 : ℂ) * (a : ℂ) = ((-6 * a : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith only [hA])]
    ring
  have hPoint (q : ℝ) : ‖saddleContourDeriv a q * kapaevSaddleHalfPhase a q‖ ≤
      C * saddleRealGaussian a q := by
    have hT := norm_saddleContourDeriv_sub_le hA.le q 0
    rw [sub_zero] at hT
    have hSum : ‖saddleContourDeriv a q‖ ≤
        ‖saddleContourDeriv a q - saddleContourDeriv a 0‖ + ‖saddleContourDeriv a 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (saddleContourDeriv a q - saddleContourDeriv a 0) (saddleContourDeriv a 0)
    have hV : ‖saddleContourDeriv a q‖ ≤ 806 * a * (1 + |q|) := by
      rw [h0] at hSum
      nlinarith only [hSum, hT, hA, abs_nonneg q]
    rw [norm_mul]
    calc
      _ ≤ (806 * a * (1 + |q|)) * ‖kapaevSaddleHalfPhase a q‖ :=
        mul_le_mul_of_nonneg_right hV (norm_nonneg _)
      _ = (806 * a) * ((1 + |q|) * ‖kapaevSaddleHalfPhase a q‖) := by ring
      _ ≤ (806 * a) * (2 * E * saddleRealGaussian a q) :=
        mul_le_mul_of_nonneg_left (norm_kapaevSaddleHalfPhase_one_add_abs_gaussian_le ha q)
          (by positivity)
      _ = _ := by dsimp only [C]; ring
  rw [Lp.norm_toLp]
  change lpNorm (fun q => saddleContourDeriv a q * kapaevSaddleHalfPhase a q)
    2 (volume : Measure ℝ) ≤ _
  refine (lpNorm_mono_real (saddleRealGaussian_mul_memLp hA C) hPoint).trans_eq ?_
  rw [lpNorm_saddleRealGaussian_mul hA hC]
  dsimp only [C, E]
  have hs : a / Real.sqrt a = Real.sqrt a :=
    (div_eq_iff (Real.sqrt_pos.mpr hA).ne').mpr (by rw [← pow_two, Real.sq_sqrt hA.le])
  calc
    _ = (1612 * Real.sqrt (Real.sqrt (Real.pi / 2))) * (a / Real.sqrt a) *
        Real.exp (-(24 / 5 : ℝ) * saddleScale a) := by ring
    _ = _ := by rw [hs]

end WP.Analysis.PainleveKapaevSaddleActual
