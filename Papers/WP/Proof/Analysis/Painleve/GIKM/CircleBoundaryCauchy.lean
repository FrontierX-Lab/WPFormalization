import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery

/-! The two Fourier Cauchy boundary operators on an oriented circle. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

/-- The L² space for the normalized angular measure of period one. -/
abbrev CircleCauchyL2 := Lp ℂ 2 (@AddCircle.haarAddCircle 1 (Fact.mk (by norm_num)))

private abbrev CircleFourierL2 := lp (fun _ : ℤ => ℂ) 2
private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private def restrictCircleFrequency (s : Set ℤ) (f : CircleFourierL2) : CircleFourierL2 :=
  ⟨s.indicator f, (lp.memℓp f).mono' fun n => by
    by_cases hn : n ∈ s
    · rw [indicator_of_mem hn]
    · rw [indicator_of_notMem hn, norm_zero]; exact norm_nonneg _⟩

private lemma norm_restrictCircleFrequency_le (s : Set ℤ) (f : CircleFourierL2) :
    ‖restrictCircleFrequency s f‖ ≤ ‖f‖ := by
  apply lp.norm_mono (by norm_num)
  intro n
  change ‖s.indicator f n‖ ≤ ‖f n‖
  by_cases hn : n ∈ s
  · rw [indicator_of_mem hn]
  · rw [indicator_of_notMem hn, norm_zero]; exact norm_nonneg _

private def circleFourier : CircleCauchyL2 ≃ₗᵢ[ℂ] CircleFourierL2 :=
  (fourierBasis (T := 1)).repr

/-- The inside circle Cauchy boundary uses the nonnegative Fourier modes. -/
def insideCircleCauchyProjection (f : CircleCauchyL2) : CircleCauchyL2 :=
  circleFourier.symm (restrictCircleFrequency (Ici 0) (circleFourier f))

/-- The outside Cauchy boundary uses minus the strictly negative Fourier modes. -/
def outsideCircleCauchyProjection (f : CircleCauchyL2) : CircleCauchyL2 :=
  -circleFourier.symm (restrictCircleFrequency (Iio 0) (circleFourier f))

theorem norm_insideCircleCauchyProjection_le (f : CircleCauchyL2) :
    ‖insideCircleCauchyProjection f‖ ≤ ‖f‖ := by
  rw [insideCircleCauchyProjection, LinearIsometryEquiv.norm_map, ← circleFourier.norm_map f]
  exact norm_restrictCircleFrequency_le _ _

theorem norm_outsideCircleCauchyProjection_le (f : CircleCauchyL2) :
    ‖outsideCircleCauchyProjection f‖ ≤ ‖f‖ := by
  rw [outsideCircleCauchyProjection, norm_neg, LinearIsometryEquiv.norm_map,
    ← circleFourier.norm_map f]
  exact norm_restrictCircleFrequency_le _ _

/-- The literal orientations have the exact inside-minus-outside jump. -/
theorem inside_sub_outsideCircleCauchyProjection (f : CircleCauchyL2) :
    insideCircleCauchyProjection f - outsideCircleCauchyProjection f = f := by
  let g := circleFourier f
  have h : restrictCircleFrequency (Ici 0) g + restrictCircleFrequency (Iio 0) g = g := by
    ext n
    change (Ici 0).indicator g n + (Iio 0).indicator g n = g n
    rcases le_or_gt 0 n with hn | hn
    · rw [indicator_of_mem (show n ∈ Ici (0 : ℤ) from hn),
        indicator_of_notMem (show n ∉ Iio (0 : ℤ) from not_lt.mpr hn), add_zero]
    · rw [indicator_of_notMem (show n ∉ Ici (0 : ℤ) from not_le.mpr hn),
        indicator_of_mem (show n ∈ Iio (0 : ℤ) from hn), zero_add]
  rw [insideCircleCauchyProjection, outsideCircleCauchyProjection, sub_neg_eq_add,
    ← circleFourier.symm.map_add]
  exact (congrArg circleFourier.symm h).trans (circleFourier.symm_apply_apply f)

private lemma restrictCircleFrequency_sub (s : Set ℤ) (f g : CircleFourierL2) :
    restrictCircleFrequency s (f - g) =
      restrictCircleFrequency s f - restrictCircleFrequency s g := by
  ext n
  change s.indicator (f - g) n = s.indicator f n - s.indicator g n
  by_cases hn : n ∈ s
  · rw [indicator_of_mem hn, indicator_of_mem hn, indicator_of_mem hn]
    rfl
  · simp only [indicator_of_notMem hn, sub_zero]

theorem outsideCircleCauchyProjection_sub (f g : CircleCauchyL2) :
    outsideCircleCauchyProjection (f - g) =
      outsideCircleCauchyProjection f - outsideCircleCauchyProjection g := by
  simp only [outsideCircleCauchyProjection, map_sub, restrictCircleFrequency_sub]
  abel

private def radialCircleWeight (r : ℝ) (n : ℤ) : ℝ := (min 1 |r|) ^ n.natAbs

private lemma radialCircleWeight_bounds (r : ℝ) (n : ℤ) :
    0 ≤ radialCircleWeight r n ∧ radialCircleWeight r n ≤ 1 := by
  unfold radialCircleWeight
  have h : 0 ≤ min (1 : ℝ) |r| := le_min zero_le_one (abs_nonneg _)
  exact ⟨pow_nonneg h _, pow_le_one₀ h (min_le_left _ _)⟩

private def dampCircleFrequency (r : ℝ) (f : CircleFourierL2) : CircleFourierL2 :=
  ⟨fun n => (radialCircleWeight r n : ℂ) * f n, (lp.memℓp f).mono' fun n => by
    obtain ⟨h₀, h₁⟩ := radialCircleWeight_bounds r n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀]
    exact mul_le_of_le_one_left (norm_nonneg _) h₁⟩

private lemma tendsto_dampCircleFrequency (f : CircleFourierL2) :
    Tendsto (fun r => dampCircleFrequency r f) (𝓝 (1 : ℝ)) (𝓝 f) := by
  let D := fun r : ℝ => dampCircleFrequency r f - f
  have hSquare (g : CircleFourierL2) : ‖g‖ ^ (2 : ℕ) = ∑' n : ℤ, ‖g n‖ ^ (2 : ℕ) := by
    have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) g
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hSum : Summable (fun n : ℤ => ‖f n‖ ^ (2 : ℕ)) := by
    have h := (lp.memℓp f).summable (p := (2 : ℝ≥0∞)) (by norm_num)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hPoint (n : ℤ) : Tendsto (fun r : ℝ => ‖D r n‖ ^ (2 : ℕ)) (𝓝 1) (𝓝 0) := by
    have hW : Continuous (fun r => (radialCircleWeight r n : ℂ)) := by
      unfold radialCircleWeight
      fun_prop
    have hF : Continuous (fun _ : ℝ => f n) := continuous_const
    have h := ((hW.mul hF).sub hF).norm.pow 2
    have hAt : Tendsto (fun r : ℝ => ‖(radialCircleWeight r n : ℂ) * f n - f n‖ ^ (2 : ℕ))
        (𝓝 1) (𝓝 (‖(radialCircleWeight 1 n : ℂ) * f n - f n‖ ^ (2 : ℕ))) :=
      h.continuousAt.tendsto
    change Tendsto (fun r : ℝ => ‖(radialCircleWeight r n : ℂ) * f n - f n‖ ^ (2 : ℕ))
      (𝓝 1) (𝓝 0)
    simpa only [radialCircleWeight, abs_one, min_self, one_pow, Complex.ofReal_one, one_mul,
      sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hAt
  have hBound (r : ℝ) (n : ℤ) : ‖D r n‖ ^ (2 : ℕ) ≤ ‖f n‖ ^ (2 : ℕ) := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖(radialCircleWeight r n : ℂ) * f n - f n‖ ≤ ‖f n‖
    have h : (radialCircleWeight r n : ℂ) * f n - f n =
        ((radialCircleWeight r n - 1 : ℝ) : ℂ) * f n := by push_cast; ring
    rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨h₀, h₁⟩ := radialCircleWeight_bounds r n
    rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hSumLim : Tendsto (fun r => ∑' n : ℤ, ‖D r n‖ ^ (2 : ℕ)) (𝓝 1) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (g := fun _ : ℤ => (0 : ℝ)) hSum hPoint
      (.of_forall fun r n => by
        have h₀ : 0 ≤ ‖D r n‖ ^ (2 : ℕ) := sq_nonneg _
        simpa only [Real.norm_eq_abs, abs_of_nonneg h₀] using hBound r n)
    simpa only [tsum_zero] using h
  have hSq : Tendsto (fun r => ‖D r‖ ^ (2 : ℕ)) (𝓝 1) (𝓝 0) := by
    simp_rw [hSquare]
    exact hSumLim
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hRoot := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, dist_eq_norm, D]
    using hRoot

/-- The regular radial Fourier family inside the oriented circle. -/
def insideCircleCauchyAtRadius (r : ℝ) (f : CircleCauchyL2) : CircleCauchyL2 :=
  circleFourier.symm (dampCircleFrequency r (restrictCircleFrequency (Ici 0) (circleFourier f)))

/-- The exterior radial family parametrized by the reciprocal radius. -/
def outsideCircleCauchyAtInverseRadius (r : ℝ) (f : CircleCauchyL2) : CircleCauchyL2 :=
  -circleFourier.symm (dampCircleFrequency r (restrictCircleFrequency (Iio 0) (circleFourier f)))

/-- Strong L² convergence of the interior radial family at the boundary. -/
theorem tendsto_insideCircleCauchyAtRadius (f : CircleCauchyL2) :
    Tendsto (fun r => insideCircleCauchyAtRadius r f) (𝓝 1) (𝓝 (insideCircleCauchyProjection f)) :=
  circleFourier.symm.continuous.continuousAt.tendsto.comp (tendsto_dampCircleFrequency _)

/-- Strong L² convergence of the exterior family at reciprocal radius one. -/
theorem tendsto_outsideCircleCauchyAtInverseRadius (f : CircleCauchyL2) :
    Tendsto (fun r => outsideCircleCauchyAtInverseRadius r f) (𝓝 1)
      (𝓝 (outsideCircleCauchyProjection f)) :=
  (circleFourier.symm.continuous.continuousAt.tendsto.comp (tendsto_dampCircleFrequency _)).neg

/-- Interior radial evaluation damps the original nonnegative Fourier coefficient by its power. -/
theorem fourierCoeff_insideCircleCauchyAtRadius {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (f : CircleCauchyL2) (n : ℤ) :
    fourierCoeff (insideCircleCauchyAtRadius r f : AddCircle (1 : ℝ) → ℂ) n =
      if 0 ≤ n then ((r ^ n.natAbs : ℝ) : ℂ) * fourierCoeff f n else 0 := by
  simp only [← fourierBasis_repr]
  change (circleFourier (insideCircleCauchyAtRadius r f)) n = _
  rw [insideCircleCauchyAtRadius, circleFourier.apply_symm_apply]
  change (radialCircleWeight r n : ℂ) * (Ici 0).indicator (circleFourier f) n = _
  rw [radialCircleWeight, abs_of_nonneg hr₀, min_eq_right hr₁]
  by_cases h : 0 ≤ n
  · rw [indicator_of_mem (show n ∈ Ici (0 : ℤ) from h), ite_eq_left h]
    rfl
  · rw [indicator_of_notMem (show n ∉ Ici (0 : ℤ) from h), ite_eq_right h, mul_zero]

/-- Reciprocal exterior radial evaluation damps minus the original negative Fourier coefficient. -/
theorem fourierCoeff_outsideCircleCauchyAtInverseRadius {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (f : CircleCauchyL2) (n : ℤ) :
    fourierCoeff (outsideCircleCauchyAtInverseRadius r f : AddCircle (1 : ℝ) → ℂ) n =
      if n < 0 then -((r ^ n.natAbs : ℝ) : ℂ) * fourierCoeff f n else 0 := by
  simp only [← fourierBasis_repr]
  change (circleFourier (outsideCircleCauchyAtInverseRadius r f)) n = _
  rw [outsideCircleCauchyAtInverseRadius, map_neg, circleFourier.apply_symm_apply]
  change -((radialCircleWeight r n : ℂ) * (Iio 0).indicator (circleFourier f) n) = _
  rw [radialCircleWeight, abs_of_nonneg hr₀, min_eq_right hr₁]
  by_cases h : n < 0
  · rw [indicator_of_mem (show n ∈ Iio (0 : ℤ) from h), ite_eq_left h, neg_mul]
    rfl
  · rw [indicator_of_notMem (show n ∉ Iio (0 : ℤ) from h), ite_eq_right h, mul_zero, neg_zero]

end WP.Analysis.PainleveCauchyActual
