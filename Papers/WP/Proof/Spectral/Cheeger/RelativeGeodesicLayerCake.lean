import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The measure-theoretic part of the relative Cheeger argument of Lemma M.1. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace WP.Spectral.RelativeGeodesic

variable {X : Type*} [MeasurableSpace X]

private theorem half_area_layerCake (μ : Measure X) (perimeter : Set X → ℝ≥0∞)
    {h : ℝ≥0∞} (hh : h ≠ ⊤) {u : X → ℝ}
    (hu : Measurable u) (hu₀ : ∀ x, 0 ≤ u x)
    (hu_half : μ {x | 0 < u x} ≤ μ univ / 2)
    (hcut : ∀ A, MeasurableSet A → μ A ≤ μ univ / 2 → h * μ A ≤ perimeter A) :
    h * (∫⁻ x, ENNReal.ofReal (u x) ∂μ) ≤
      ∫⁻ t in Ioi (0 : ℝ), perimeter {x | t < u x} := by
  rw [lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall hu₀) hu.aemeasurable,
    ← lintegral_const_mul' _ _ hh]
  apply lintegral_mono_ae
  filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
    with t ht
  have hsubset : {x | t < u x} ⊆ {x | 0 < u x} := by
    intro x hx
    exact lt_trans (show 0 < t from ht) (show t < u x from hx)
  exact hcut _ (measurableSet_lt measurable_const hu) ((measure_mono hsubset).trans hu_half)

private theorem squared_mass_le_energy_of_L1_bound (μ : Measure X)
    {a d : X → ℝ≥0∞} (ha : AEMeasurable a μ) (hd : AEMeasurable d μ)
    (h : ℝ≥0∞) (hM : (∫⁻ x, a x ^ (2 : ℕ) ∂μ) ≠ ⊤)
    (hL1 : h * (∫⁻ x, a x ^ (2 : ℕ) ∂μ) ≤ 2 * (∫⁻ x, a x * d x ∂μ)) :
    h ^ (2 : ℕ) / 4 * (∫⁻ x, a x ^ (2 : ℕ) ∂μ) ≤ ∫⁻ x, d x ^ (2 : ℕ) ∂μ := by
  let M := ∫⁻ x, a x ^ (2 : ℕ) ∂μ
  let E := ∫⁻ x, d x ^ (2 : ℕ) ∂μ
  by_cases hM₀ : M = 0
  · change h ^ (2 : ℕ) / 4 * M ≤ E
    simp [hM₀]
  have h₂ (x : ℝ≥0∞) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
    exact_mod_cast ENNReal.rpow_natCast x 2
  have hroot (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
    rw [← h₂, ← ENNReal.rpow_mul]
    norm_num
  have hCS : (∫⁻ x, a x * d x ∂μ) ≤ M ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) := by
    simpa only [Pi.mul_apply, h₂, M, E] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ha hd
  have hsq : (h ^ (2 : ℕ) * M) * M ≤ (4 * E) * M := by
    have hbound : h * M ≤ 2 * (M ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ)) :=
      hL1.trans (mul_le_mul_of_nonneg_left hCS zero_le)
    calc
      (h ^ (2 : ℕ) * M) * M = (h * M) ^ (2 : ℕ) := by rw [mul_pow, pow_two M, mul_assoc]
      _ ≤ (2 * (M ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ))) ^ (2 : ℕ) :=
        pow_le_pow_left' hbound 2
      _ = (4 * E) * M := by rw [mul_pow, mul_pow, hroot, hroot, mul_comm M, ← mul_assoc]; norm_num
  have hscale : h ^ (2 : ℕ) * M ≤ 4 * E := by
    calc
      h ^ (2 : ℕ) * M = ((h ^ (2 : ℕ) * M) * M) * M⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hM₀ hM, mul_one]
      _ ≤ ((4 * E) * M) * M⁻¹ := mul_le_mul_of_nonneg_right hsq zero_le
      _ = 4 * E := by rw [mul_assoc, ENNReal.mul_inv_cancel hM₀ hM, mul_one]
  change h ^ (2 : ℕ) / 4 * M ≤ E
  rw [div_eq_mul_inv, mul_right_comm]
  exact (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
    (by simpa only [mul_comm E] using hscale)

/-- For a real function with median c, a lower perimeter bound on half-area sets plus the
two positive-part coarea inequalities give the sharp Cheeger factor h²/4.
The perimeter of the level sets must come from the given geometry. -/
theorem median_cheeger_of_relative_coarea (μ : Measure X)
    (perimeter : Set X → ℝ≥0∞) {f : X → ℝ} (hf : Measurable f)
    {d : X → ℝ≥0∞} (hd : AEMeasurable d μ) (c : ℝ)
    (hc_plus : μ {x | c < f x} ≤ μ univ / 2)
    (hc_minus : μ {x | f x < c} ≤ μ univ / 2)
    {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hcut : ∀ A, MeasurableSet A → μ A ≤ μ univ / 2 → h * μ A ≤ perimeter A)
    (hM : (∫⁻ x, ENNReal.ofReal ((f x - c) ^ 2) ∂μ) ≠ ⊤)
    (hplus : (∫⁻ t in Ioi (0 : ℝ), perimeter {x | t < (max (f x - c) 0) ^ 2}) ≤
      2 * (∫⁻ x, ENNReal.ofReal (max (f x - c) 0) * d x ∂μ))
    (hminus : (∫⁻ t in Ioi (0 : ℝ), perimeter {x | t < (max (c - f x) 0) ^ 2}) ≤
      2 * (∫⁻ x, ENNReal.ofReal (max (c - f x) 0) * d x ∂μ)) :
    h ^ (2 : ℕ) / 4 * (∫⁻ x, ENNReal.ofReal ((f x - c) ^ 2) ∂μ) ≤
      ∫⁻ x, d x ^ (2 : ℕ) ∂μ := by
  let partPlus := fun x => max (f x - c) 0
  let partMinus := fun x => max (c - f x) 0
  let a := fun x => ENNReal.ofReal |f x - c|
  have hmeasPlus : Measurable partPlus := (hf.sub measurable_const).max measurable_const
  have hmeasMinus : Measurable partMinus := (measurable_const.sub hf).max measurable_const
  have ha : Measurable a :=
    (continuous_abs.measurable.comp (hf.sub measurable_const)).ennreal_ofReal
  have heq_sq (x : X) : a x ^ (2 : ℕ) = ENNReal.ofReal ((f x - c) ^ 2) := by
    change ENNReal.ofReal |f x - c| ^ (2 : ℕ) = _
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have heq_parts (x : X) :
      ENNReal.ofReal (partPlus x ^ 2) + ENNReal.ofReal (partMinus x ^ 2) = a x ^ (2 : ℕ) := by
    rw [heq_sq]
    by_cases hfc : c ≤ f x
    · simp [partPlus, partMinus, max_eq_left (sub_nonneg.mpr hfc),
        max_eq_right (sub_nonpos.mpr hfc)]
    · have hc_le := le_of_lt (lt_of_not_ge hfc)
      have heq : (c - f x) ^ 2 = (f x - c) ^ 2 := by ring
      simp only [partPlus, partMinus, max_eq_left (sub_nonneg.mpr hc_le),
        max_eq_right (sub_nonpos.mpr hc_le), zero_pow (by decide : (2 : ℕ) ≠ 0),
        ENNReal.ofReal_zero, zero_add, heq]
  have heq_abs (x : X) : ENNReal.ofReal (partPlus x) + ENNReal.ofReal (partMinus x) = a x := by
    by_cases hfc : c ≤ f x
    · simp [partPlus, partMinus, a, max_eq_left (sub_nonneg.mpr hfc),
        max_eq_right (sub_nonpos.mpr hfc), abs_of_nonneg (sub_nonneg.mpr hfc)]
    · have hc_le := le_of_lt (lt_of_not_ge hfc)
      simp [partPlus, partMinus, a, max_eq_left (sub_nonneg.mpr hc_le),
        max_eq_right (sub_nonpos.mpr hc_le), abs_of_nonpos (sub_nonpos.mpr hc_le), neg_sub]
  have hhalfPlus : μ {x | 0 < partPlus x ^ 2} ≤ μ univ / 2 := by
    apply (measure_mono ?_).trans hc_plus
    intro x hx
    change 0 < max (f x - c) 0 ^ 2 at hx
    change c < f x
    by_contra! hfc
    simp [max_eq_right (sub_nonpos.mpr hfc)] at hx
  have hhalfMinus : μ {x | 0 < partMinus x ^ 2} ≤ μ univ / 2 := by
    apply (measure_mono ?_).trans hc_minus
    intro x hx
    change 0 < max (c - f x) 0 ^ 2 at hx
    change f x < c
    by_contra! hfc
    simp [max_eq_right (sub_nonpos.mpr hfc)] at hx
  have hp := (half_area_layerCake μ perimeter hh (hmeasPlus.pow_const 2)
    (fun x => sq_nonneg (partPlus x)) hhalfPlus hcut).trans hplus
  have hm := (half_area_layerCake μ perimeter hh (hmeasMinus.pow_const 2)
    (fun x => sq_nonneg (partMinus x)) hhalfMinus hcut).trans hminus
  have hL1 :
      h * (∫⁻ x, a x ^ (2 : ℕ) ∂μ) ≤ 2 * (∫⁻ x, a x * d x ∂μ) := by
    calc
      h * (∫⁻ x, a x ^ (2 : ℕ) ∂μ) =
          h * (∫⁻ x, ENNReal.ofReal (partPlus x ^ 2) ∂μ) +
            h * (∫⁻ x, ENNReal.ofReal (partMinus x ^ 2) ∂μ) := by
        simp_rw [← heq_parts]
        rw [lintegral_add_left ((hmeasPlus.pow_const 2).ennreal_ofReal), mul_add]
      _ ≤ 2 * (∫⁻ x, ENNReal.ofReal (partPlus x) * d x ∂μ) +
          2 * (∫⁻ x, ENNReal.ofReal (partMinus x) * d x ∂μ) := add_le_add hp hm
      _ = 2 * (∫⁻ x, a x * d x ∂μ) := by
        have hmeas_prod : AEMeasurable (fun x => ENNReal.ofReal (partPlus x) * d x) μ :=
          hmeasPlus.ennreal_ofReal.aemeasurable.mul hd
        rw [← mul_add, ← lintegral_add_left' hmeas_prod]
        simp_rw [← add_mul, heq_abs]
  simpa only [heq_sq] using squared_mass_le_energy_of_L1_bound μ ha.aemeasurable hd h
    (by simpa only [heq_sq] using hM) hL1

end WP.Spectral.RelativeGeodesic
