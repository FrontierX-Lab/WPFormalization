import Mathlib.Probability.CDF
import Mathlib.Tactic

/-! Median selection for the two half-area level-set bounds of M.1. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private theorem real_probability_median (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ m : ℝ, ν (Iio m) ≤ 1 / 2 ∧ ν (Ioi m) ≤ 1 / 2 := by
  let S := {t : ℝ | 1 / 2 ≤ cdf ν t}
  have hS : S.Nonempty := by
    have h := (tendsto_cdf_atTop ν).eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨t, ht⟩ := h.exists
    exact ⟨t, ht.le⟩
  have hSb : BddBelow S := by
    have h := (tendsto_cdf_atBot ν).eventually_lt_const (by norm_num : 0 < (1 / 2 : ℝ))
    obtain ⟨t, ht⟩ := h.exists
    refine ⟨t, fun x hx => le_of_not_gt fun hxt => ?_⟩
    exact ht.not_ge (hx.trans (monotone_cdf ν hxt.le))
  let m := sInf S
  have hright : 1 / 2 ≤ cdf ν m := by
    have hcont : ContinuousWithinAt (cdf ν) (Ioi m) m :=
      continuousWithinAt_Ioi_iff_Ici.mpr ((cdf ν).right_continuous m)
    apply ge_of_tendsto hcont.tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨x, hx, hxt⟩ := exists_lt_of_csInf_lt hS ht
    exact hx.trans (monotone_cdf ν hxt.le)
  have hleft : Function.leftLim (cdf ν) m ≤ 1 / 2 := by
    apply le_of_tendsto ((monotone_cdf ν).tendsto_leftLim m)
    filter_upwards [self_mem_nhdsWithin] with t ht
    by_contra! h
    exact (not_lt_of_ge (csInf_le hSb (show t ∈ S from h.le))) ht
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  refine ⟨m, ?_, ?_⟩
  · rw [← measure_cdf ν, (cdf ν).measure_Iio (tendsto_cdf_atBot ν), sub_zero]
    exact (ENNReal.ofReal_le_ofReal hleft).trans_eq hhalf
  · rw [← measure_cdf ν, (cdf ν).measure_Ioi (tendsto_cdf_atTop ν)]
    exact (ENNReal.ofReal_le_ofReal (show 1 - cdf ν m ≤ 1 / 2 by linarith)).trans_eq hhalf

/-- Atoms at the median lie outside both strict sides. -/
theorem measurable_exists_median {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] {f : Y → ℝ} (hf : Measurable f) :
    ∃ m : ℝ, μ {x | f x < m} ≤ 1 / 2 ∧ μ {x | m < f x} ≤ 1 / 2 := by
  let : IsProbabilityMeasure (μ.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩
  obtain ⟨m, hleft, hright⟩ := real_probability_median (μ.map f)
  rw [Measure.map_apply hf measurableSet_Iio] at hleft
  rw [Measure.map_apply hf measurableSet_Ioi] at hright
  exact ⟨m, hleft, hright⟩

/-- The median split uses half of the actual area on a finite-area piece. -/
theorem measurable_exists_finite_measure_median {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {f : Y → ℝ} (hf : Measurable f) :
    ∃ m : ℝ, μ {x | f x < m} ≤ μ univ / 2 ∧ μ {x | m < f x} ≤ μ univ / 2 := by
  let M := μ univ
  have htop : M ≠ ∞ := measure_ne_top μ univ
  by_cases hzero : M = 0
  · have h (s : Set Y) : μ s = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono (subset_univ s)).trans_eq hzero)
    exact ⟨0, (h _).le.trans zero_le, (h _).le.trans zero_le⟩
  let ν : Measure Y := M⁻¹ • μ
  let : IsProbabilityMeasure ν :=
    ⟨by
      change M⁻¹ * M = 1
      exact ENNReal.inv_mul_cancel hzero htop⟩
  obtain ⟨m, hleft, hright⟩ := measurable_exists_median ν hf
  have hhalf (s : Set Y) (hs : ν s ≤ 1 / 2) : μ s ≤ M / 2 := by
    change M⁻¹ * μ s ≤ 1 / 2 at hs
    have hdiv : μ s / M ≤ 1 / 2 := by simpa only [div_eq_mul_inv, mul_comm] using hs
    have hmul := (ENNReal.div_le_iff_le_mul (Or.inl hzero) (Or.inl htop)).mp hdiv
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hmul
  exact ⟨m, hhalf _ hleft, hhalf _ hright⟩

end WP.Spectral.RelativeGeodesic
