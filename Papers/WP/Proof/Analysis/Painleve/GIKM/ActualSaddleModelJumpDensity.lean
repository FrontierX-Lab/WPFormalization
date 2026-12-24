import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleCoefficient
import Papers.WP.Proof.Analysis.Painleve.GIKM.SaddleContourMatrixSmallNorm
import Mathlib.MeasureTheory.Function.L2Space

/-! The actual saddle model has a small original jump on the full contour. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Matrix
open scoped NNReal Topology Matrix.Norms.Elementwise

/-- The original exponential on the entire downward saddle contour. -/
def saddleJumpExponential (a q : ℝ) : ℂ := Complex.exp (2 * kapaevG a (saddleContour a q))

private lemma saddleJumpExponential_eq {a : ℝ} (ha : 0 < a) (q : ℝ) :
    saddleJumpExponential a q = (Real.exp (2 * saddleScale a * saddleCore q) : ℂ) := by
  rw [saddleJumpExponential, kapaevG_contour ha]
  norm_cast
  rw [mul_assoc]

lemma norm_saddleJumpExponential_le {a : ℝ} (ha : 0 < a) (q : ℝ) :
    ‖saddleJumpExponential a q‖ ≤ Real.exp (-(48 / 5 : ℝ) * saddleScale a) *
      Real.exp (-(288 / 5 : ℝ) * saddleScale a * q ^ 2) := by
  have h := kapaevG_contour_descent ha q
  rw [kapaevG_contour ha, kapaevG_saddle ha] at h
  simp only [Complex.sub_re, Complex.ofReal_re] at h
  rw [saddleJumpExponential_eq ha, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  linarith only [h]

lemma saddleJumpExponential_memLp {a : ℝ} (ha : 0 < a) :
    MemLp (saddleJumpExponential a) 2 volume := by
  have hc : Continuous (saddleJumpExponential a) := by
    rw [show saddleJumpExponential a = _ from funext (saddleJumpExponential_eq ha)]
    exact Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (saddleCore_continuous.const_mul (2 * saddleScale a)))
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  let c : ℝ := (288 / 5) * saddleScale a
  let d : ℝ := Real.exp (-(48 / 5 : ℝ) * saddleScale a)
  have hPos : 0 < 2 * c := by dsimp [c]; positivity [saddleScale_pos ha]
  have hG := (integrable_exp_neg_mul_sq hPos).const_mul (d ^ 2)
  apply hG.mono' ((hc.norm.pow 2).aestronglyMeasurable)
  exact .of_forall fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_saddleJumpExponential_le ha q) 2
    refine h.trans_eq ?_
    rw [mul_pow]
    congr 1
    rw [pow_two, ← Real.exp_add]
    congr 1
    dsimp [c]
    ring

private def saddleModelJumpEntry (a : ℝ) (σ : ℂ) (i j : Fin 2) (q : ℝ) : ℂ :=
  (σ / 2 * saddleModelMatrix a i j) * saddleJumpExponential a q

private lemma saddleModelJumpEntry_memLp {a : ℝ} (ha : 0 < a) (σ : ℂ) (i j : Fin 2) :
    MemLp (saddleModelJumpEntry a σ i j) 2 volume :=
  (saddleJumpExponential_memLp ha).const_mul _

/-- The literal nilpotent jump of the original downward saddle model. -/
def saddleModelJumpDensity {a : ℝ} (ha : 0 < a) (σ : ℂ) : SaddleMatrixDensity :=
  fun i j => (saddleModelJumpEntry_memLp ha σ i j).toLp (saddleModelJumpEntry a σ i j)

/-- The L² matrix jump has the original pointwise entries almost everywhere. -/
theorem saddleModelJumpDensity_ae {a : ℝ} (ha : 0 < a) (σ : ℂ) (i j : Fin 2) :
    (saddleModelJumpDensity ha σ i j : ℝ → ℂ) =ᵐ[volume]
      fun q => (σ / 2 * saddleModelMatrix a i j) * saddleJumpExponential a q :=
  (saddleModelJumpEntry_memLp ha σ i j).coeFn_toLp

private def saddleModelJumpBound (a : ℝ) (σ : ℂ) : ℝ≥0 :=
  ⟨‖σ‖ / 2 * ‖saddleModelMatrix a‖ * Real.exp (-(48 / 5 : ℝ) * saddleScale a), by positivity⟩

private lemma norm_saddleModelJumpDensity_le {a : ℝ} (ha : 0 < a) (σ : ℂ) (i j : Fin 2) :
    ∀ᵐ q ∂volume, ‖saddleModelJumpDensity ha σ i j q‖ ≤ saddleModelJumpBound a σ := by
  filter_upwards [saddleModelJumpDensity_ae ha σ i j] with q hq
  have hNeg : -(288 / 5 : ℝ) * saddleScale a * q ^ 2 ≤ 0 := by
    have h := mul_nonneg (saddleScale_pos ha).le (sq_nonneg q)
    nlinarith only [h]
  have hExp : ‖saddleJumpExponential a q‖ ≤ Real.exp (-(48 / 5 : ℝ) * saddleScale a) :=
    (norm_saddleJumpExponential_le ha q).trans (mul_le_of_le_one_right (Real.exp_pos _).le
      ((Real.exp_le_exp.mpr hNeg).trans_eq Real.exp_zero))
  rw [hq, norm_mul, norm_mul, norm_div, Complex.norm_two]
  have hEntry := Matrix.norm_entry_le_entrywise_sup_norm (saddleModelMatrix a) (i := i) (j := j)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hEntry (by positivity)) hExp
    (norm_nonneg _) (by positivity)

lemma norm_saddleModelMatrix_le {a : ℝ} (ha : 1 ≤ a) : ‖saddleModelMatrix a‖ ≤ 3 * a := by
  have hA : 0 < a := by linarith
  have hr : 1 ≤ Real.sqrt (3 * a) := Real.one_le_sqrt.mpr (by linarith)
  have hr' : Real.sqrt (3 * a) ≤ 3 * a := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  apply (Matrix.norm_le_iff (show 0 ≤ 3 * a by positivity)).mpr
  intro i j
  fin_cases i <;> fin_cases j
  · simp [saddleModelMatrix]; linarith
  · simpa [saddleModelMatrix, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hr'
  · have hInv := inv_le_one_of_one_le₀ hr
    change ‖(Real.sqrt (3 * a) : ℂ)⁻¹‖ ≤ 3 * a
    rw [norm_inv, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith
  · simp [saddleModelMatrix]; linarith

/-- The literal saddle model matrix jump is eventually small on the full
original contour. Its matrix singular-integral correction has the original jump. -/
theorem eventually_saddleModelJump_small_norm (σ : ℂ) : ∀ᶠ a : ℝ in atTop,
    ∃ ha : 0 < a, ∃ u : SaddleMatrixDensity,
      ∃ q : ℝ≥0, ∃ hw : ∀ i j, ∀ᵐ x ∂volume, ‖saddleModelJumpDensity ha σ i j x‖ ≤ q,
      saddleBoundaryBound * (2 * q) < 1 ∧
      u = lowerSaddleMatrixBoundary ha (saddleModelJumpDensity ha σ +
        PainleveCauchyActual.mulContourMatrixJump u (saddleModelJumpDensity ha σ) hw) := by
  let M : ℝ := saddleBoundaryBound
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (M * (3 * ‖σ‖))] with a ha hLarge
  have ha₀ : 0 < a := by linarith
  let q := saddleModelJumpBound a σ
  have hS : a ^ 2 ≤ saddleScale a := by
    unfold saddleScale
    exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_sqrt.mpr (by linarith))
  have hE : a ^ 2 ≤ Real.exp ((48 / 5 : ℝ) * saddleScale a) := by
    have hs := saddleScale_pos ha₀
    exact (show a ^ 2 ≤ (48 / 5 : ℝ) * saddleScale a + 1 by linarith).trans (Real.add_one_le_exp _)
  have hInv : Real.exp (-(48 / 5 : ℝ) * saddleScale a) ≤ (a ^ 2)⁻¹ := by
    rw [show -(48 / 5 : ℝ) * saddleScale a = -((48 / 5 : ℝ) * saddleScale a) by ring, Real.exp_neg]
    exact inv_anti₀ (sq_pos_of_pos ha₀) hE
  have hQ : (q : ℝ) ≤ (‖σ‖ / 2 * (3 * a)) * (a ^ 2)⁻¹ := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left (norm_saddleModelMatrix_le ha) (by positivity))
      hInv (Real.exp_pos _).le (by positivity)
  have hC : M * (2 * (q : ℝ)) < 1 := calc
    _ ≤ M * (2 * ((‖σ‖ / 2 * (3 * a)) * (a ^ 2)⁻¹)) := by gcongr
    _ = (M * (3 * ‖σ‖)) / a := by field_simp [ha₀.ne']
    _ < 1 := (div_lt_iff₀ ha₀).mpr (by simpa using hLarge)
  have hSmall : saddleBoundaryBound * (2 * q) < 1 := by exact_mod_cast hC
  let hw := norm_saddleModelJumpDensity_le ha₀ σ
  obtain ⟨u, hu, _⟩ := existsUnique_saddle_matrix_small_norm_correction ha₀ _ hSmall hw
  exact ⟨ha₀, u, q, hw, hSmall, hu.1⟩

end WP.Analysis.PainleveKapaevSaddleActual
