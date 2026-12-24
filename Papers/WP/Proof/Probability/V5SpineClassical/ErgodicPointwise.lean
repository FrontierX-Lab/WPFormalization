import Vendor.Birkhoff.Pointwise
import Mathlib.Analysis.SpecificLimits.Basic

/-! The pointwise Birkhoff average in the original one-based, fixed-time normalization. -/

noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace WP.Probability.SpineClassical

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private theorem one_based_birkhoffSum (T : Ω → Ω) (Y : Ω → ℝ) (ω : Ω) (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 m, Y ((T^[i]) ω)) = birkhoffSum T Y m (T ω) := by
  symm
  unfold birkhoffSum
  apply Finset.sum_bij (fun i _ => i + 1)
  · intro i hi
    exact Finset.mem_Icc.mpr ⟨by omega,Finset.mem_range.mp hi⟩
  · intro i hi j hj he
    omega
  · intro j hj
    obtain ⟨hj1,hjm⟩ := Finset.mem_Icc.mp hj
    exact ⟨j - 1,Finset.mem_range.mpr (by omega),by omega⟩
  · intro i hi
    rw [Function.iterate_succ_apply]

/-- The stationary ergodic average at every fixed real time, with the
first index equal to one and the original normalization by `h`. -/
theorem stationary_ergodic_one_based_floor_average (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (hT : Ergodic T μ) (Y : Ω → ℝ) (hY : Integrable Y μ) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun h : ℕ =>
        (∑ i ∈ Finset.Icc 1 (Nat.floor ((h : ℝ) * t)), Y ((T^[i]) ω)) / (h : ℝ))
        atTop (𝓝 (t * ∫ ω, Y ω ∂μ)) := by
  rcases eq_or_lt_of_le ht with hzero | ht
  · subst t
    simp
  let r (n : ℕ) := Nat.floor ((n : ℝ) * t)
  let c (n : ℕ) := (r n : ℝ) / (n : ℝ)
  have hr : Tendsto r atTop atTop := by
    simpa only [r,Function.comp_def,mul_comm] using tendsto_nat_floor_mul_atTop t ht
  have hc : Tendsto c atTop (𝓝 t) := by
    simpa only [r,c,Function.comp_def,mul_comm] using
      (tendsto_nat_floor_mul_div_atTop ht.le).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hPointwise := hT.toMeasurePreserving.quasiMeasurePreserving.ae
    (WP.Probability.BirkhoffVendor.tendsto_birkhoffAverage_ae_integral hT hY)
  filter_upwards [hPointwise] with ω hω
  have hLimit := hc.mul (hω.comp hr)
  apply hLimit.congr'
  apply Eventually.of_forall
  intro n
  change c n * birkhoffAverage ℝ T Y (r n) (T ω) =
    (∑ i ∈ Finset.Icc 1 (r n), Y ((T^[i]) ω)) / (n : ℝ)
  rw [one_based_birkhoffSum]
  simp only [c,birkhoffAverage,smul_eq_mul]
  by_cases h0 : r n = 0
  · simp [h0]
  have hm : (r n : ℝ) ≠ 0 := by exact_mod_cast h0
  have hn : (n : ℝ) ≠ 0 := by
    intro hz
    have : n = 0 := by exact_mod_cast hz
    subst n
    exact h0 (by simp [r])
  field_simp

end WP.Probability.SpineClassical
