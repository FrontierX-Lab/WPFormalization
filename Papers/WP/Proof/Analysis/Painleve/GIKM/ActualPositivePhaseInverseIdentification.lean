import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualEntireLaxFlatness
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Reverse identification of the original phase inverse on the positive spectral tail. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainlevePhaseInverseActual
open Complex Set Filter Metric
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter PainleveInfinityActual
open PainleveRayActual
open scoped Topology Matrix.Norms.Elementwise

lemma quinticBranch_eventually_unique :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (0, 1), q.2 ^ 5 + q.1 * q.2 = 1 →
      quinticBranch q.1 = q.2 := by
  have hInv := complex_clm_isInvertible_of_apply_one_ne_zero _
    quinticEquation_partial_ne_zero
  obtain ⟨h, _ha, _h0, _he, hu, _hd⟩ := exists_analytic_implicit_scalar quinticEquation
    (0, 1) (quinticEquation_analytic (0, 1)) hInv
  have ht : Tendsto (fun e : ℂ => (e, quinticBranch e)) (𝓝 0) (𝓝 (0, 1)) := by
    simpa only [quinticBranch_zero, id_eq] using
      tendsto_id.prodMk_nhds quinticBranch_analytic_zero.continuousAt
  have hh : ∀ᶠ e in 𝓝 (0 : ℂ), h e = quinticBranch e := by
    filter_upwards [hu.filter_mono ht, quinticBranch_equation_eventually] with e he heq
    apply he.mp
    simpa only [quinticEquation, zero_mul, add_zero, one_pow, sub_self, sub_eq_zero] using heq
  filter_upwards [hu, hh.filter_mono continuous_fst.continuousAt] with q hq he
  intro hqeq
  rw [← he]
  apply hq.mp
  simpa only [quinticEquation, zero_mul, add_zero, one_pow, sub_self, sub_eq_zero] using hqeq

lemma ofReal_mul_cpow {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) (b : ℂ) :
    ((a : ℂ) * z) ^ b = (a : ℂ) ^ b * z ^ b := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hz), Complex.log_ofReal_mul ha hz,
    Complex.ofReal_log ha.le, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero ha0, ← Complex.cpow_def_of_ne_zero hz]

lemma positive_fifth_cpow {t : ℝ} (ht : 0 < t) :
    ((t : ℂ) ^ 5) ^ (1 / 5 : ℂ) = t := by
  rw [one_div]
  apply Complex.pow_cpow_ofNat_inv
  · rw [Complex.arg_ofReal_of_nonneg ht.le]
    have := Real.pi_pos
    linarith
  · rw [Complex.arg_ofReal_of_nonneg ht.le]
    have := Real.pi_pos
    positivity

lemma positive_square_theta (x : ℂ) {t : ℝ} (ht : 0 < t) :
    infinityTheta x ((t : ℂ) ^ 2) = (4 / 5 : ℂ) * (t : ℂ) ^ 5 + x * t := by
  rw [infinityTheta_root_form, branchRoot_square_of_re_pos (by simpa using ht)]

lemma positive_square_phaseScale {x : ℂ} {t : ℝ} (ht : 0 < t)
    (hz : 1 + (5 / 4 : ℂ) * x / (t : ℂ) ^ 4 ≠ 0) :
    phaseScale (infinityTheta x ((t : ℂ) ^ 2)) =
      (t : ℂ) * (1 + (5 / 4 : ℂ) * x / (t : ℂ) ^ 4) ^ (1 / 5 : ℂ) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have he : (5 / 4 : ℂ) * infinityTheta x ((t : ℂ) ^ 2) =
      ((t ^ 5 : ℝ) : ℂ) * (1 + (5 / 4 : ℂ) * x / (t : ℂ) ^ 4) := by
    rw [positive_square_theta x ht, Complex.ofReal_pow]
    field_simp
  rw [phaseScale, he, ofReal_mul_cpow (pow_pos ht 5) hz, Complex.ofReal_pow,
    positive_fifth_cpow ht]

lemma positive_square_phase_candidate_equation {x : ℂ} {t : ℝ}
    (ht : 0 < t) (hw : infinityTheta x ((t : ℂ) ^ 2) ≠ 0) :
    ((t : ℂ) / phaseScale (infinityTheta x ((t : ℂ) ^ 2))) ^ 5 +
      phaseEpsilon x (infinityTheta x ((t : ℂ) ^ 2)) *
        ((t : ℂ) / phaseScale (infinityTheta x ((t : ℂ) ^ 2))) = 1 := by
  have hs := phaseScale_ne_zero hw
  have hp := phaseScale_pow (infinityTheta x ((t : ℂ) ^ 2))
  have he : phaseScale (infinityTheta x ((t : ℂ) ^ 2)) ^ 5 =
      (t : ℂ) ^ 5 + (5 / 4 : ℂ) * x * t := by
    rw [hp, positive_square_theta x ht]
    ring
  unfold phaseEpsilon
  field_simp
  linear_combination -4 * he

lemma positive_square_phase_candidate_tendsto (x : ℂ) :
    Tendsto (fun t : ℝ =>
      (phaseEpsilon x (infinityTheta x ((t : ℂ) ^ 2)),
        (t : ℂ) / phaseScale (infinityTheta x ((t : ℂ) ^ 2)))) atTop (𝓝 (0, 1)) := by
  have hi : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
  have hz : Tendsto (fun t : ℝ => 1 + (5 / 4 : ℂ) * x / (t : ℂ) ^ 4) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv, inv_pow, zero_pow (by decide : 4 ≠ 0), mul_zero, add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℂ)) atTop (𝓝 1)).add
        ((hi.pow 4).const_mul ((5 / 4 : ℂ) * x))
  have hp : Tendsto (fun t : ℝ =>
      (1 + (5 / 4 : ℂ) * x / (t : ℂ) ^ 4) ^ (1 / 5 : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.one_cpow] using
      (continuousAt_cpow_const (by simp : (1 : ℂ) ∈ slitPlane)).tendsto.comp hz
  have hpi := hp.inv₀ (by norm_num : (1 : ℂ) ≠ 0)
  have hs : ∀ᶠ t : ℝ in atTop,
      phaseScale (infinityTheta x ((t : ℂ) ^ 2)) =
        (t : ℂ) * (1 + (5 / 4 : ℂ) * x / (t : ℂ) ^ 4) ^ (1 / 5 : ℂ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hz.eventually_ne (by norm_num : (1 : ℂ) ≠ 0)]
      with t ht hne
    exact positive_square_phaseScale ht hne
  have hSecond : Tendsto (fun t : ℝ =>
      (t : ℂ) / phaseScale (infinityTheta x ((t : ℂ) ^ 2))) atTop (𝓝 1) := by
    have hpi1 : Tendsto (fun t : ℝ =>
        ((1 + (5 / 4 : ℂ) * x / (t : ℂ) ^ 4) ^ (1 / 5 : ℂ))⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one] using hpi
    apply hpi1.congr'
    filter_upwards [hs, eventually_gt_atTop (0 : ℝ)] with t ht hp0
    rw [ht]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
    field_simp [ht0]
  have hFirst : Tendsto (fun t : ℝ =>
      phaseEpsilon x (infinityTheta x ((t : ℂ) ^ 2))) atTop (𝓝 0) := by
    have hh := ((hi.mul hpi).pow 4).const_mul ((5 / 4 : ℂ) * x)
    simp only [inv_one, zero_mul, zero_pow (by decide : 4 ≠ 0), mul_zero] at hh
    apply hh.congr'
    filter_upwards [hs] with t ht
    rw [phaseEpsilon, ht]
    simp only [div_eq_mul_inv]
    ring
  exact hFirst.prodMk_nhds hSecond

lemma positive_square_theta_re_tendsto (x : ℂ) :
    Tendsto (fun t : ℝ => (infinityTheta x ((t : ℂ) ^ 2)).re) atTop atTop := by
  have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hq : Tendsto (fun t : ℝ => (4 / 5 : ℝ) + x.re / t ^ 4) atTop (𝓝 (4 / 5)) := by
    simpa only [div_eq_mul_inv, inv_pow, zero_pow (by decide : 4 ≠ 0), mul_zero, add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (4 / 5 : ℝ)) atTop (𝓝 (4 / 5))).add
        ((hi.pow 4).const_mul x.re)
  apply ((tendsto_pow_atTop (by decide : 5 ≠ 0)).atTop_mul_pos (by norm_num) hq).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [positive_square_theta x ht]
  rw [← Complex.ofReal_pow]
  norm_num [Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow]
  field_simp

lemma positive_square_phase_inverse_eventually (x : ℂ) :
    ∀ᶠ t : ℝ in atTop,
      actualPhaseInverse x (infinityTheta x ((t : ℂ) ^ 2)) = (t : ℂ) ^ 2 := by
  have hu := quinticBranch_eventually_unique.filter_mono (positive_square_phase_candidate_tendsto x)
  filter_upwards [hu, eventually_gt_atTop (0 : ℝ),
    (positive_square_theta_re_tendsto x).eventually_gt_atTop 0] with t ht ht0 hRe
  have hw : infinityTheta x ((t : ℂ) ^ 2) ≠ 0 := by intro he; simp [he] at hRe
  have hh := ht (positive_square_phase_candidate_equation ht0 hw)
  rw [actualPhaseInverse, phaseRoot, hh, mul_div_cancel₀ _ (phaseScale_ne_zero hw)]

/-- Genuine reverse inverse assertion for the original branch, on an internal positive ray tail. -/
theorem actualPhaseInverse_positive_ray_eventually (x : ℂ) :
    ∀ᶠ r : ℝ in atTop, actualPhaseInverse x (infinityTheta x (r : ℂ)) = r := by
  have he := (positive_square_phase_inverse_eventually x).filter_mono Real.tendsto_sqrt_atTop
  filter_upwards [he, eventually_ge_atTop (0 : ℝ)] with r hr hr0
  change actualPhaseInverse x (infinityTheta x ((Real.sqrt r : ℂ) ^ 2)) =
    (Real.sqrt r : ℂ) ^ 2 at hr
  simpa only [← Complex.ofReal_pow, Real.sq_sqrt hr0] using hr

lemma positive_ray_theta_re_tendsto (x : ℂ) :
    Tendsto (fun r : ℝ => (infinityTheta x (r : ℂ)).re) atTop atTop := by
  apply ((positive_square_theta_re_tendsto x).comp Real.tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  dsimp only [Function.comp_def]
  rw [← Complex.ofReal_pow, Real.sq_sqrt hr]

end WP.Analysis.PainlevePhaseInverseActual
