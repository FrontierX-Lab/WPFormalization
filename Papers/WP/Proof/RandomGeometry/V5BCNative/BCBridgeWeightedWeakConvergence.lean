import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Weak convergence of bounded integrands varying continuously on compact sets. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace WP.V5.Brownian.BC

/-- A bounded compact-uniform perturbation of a weak-convergence test has vanishing error. -/
theorem integral_varying_bounded_continuous_tendsto {E : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E} (hμ : Tendsto μ atTop (𝓝 ν))
    (f : E →ᵇ ℝ) (u : ℕ → E → ℝ) (hu : ∀ n, Measurable (u n))
    (C : ℝ) (hC : 0 < C) (hBound : ∀ᶠ n in atTop, ∀ x, ‖u n x - f x‖ ≤ C)
    (hLocal : ∀ K : Set E, IsCompact K → TendstoUniformlyOn u f atTop K) :
    Tendsto (fun n => ∫ x, u n x ∂(μ n : Measure E)) atTop
      (𝓝 (∫ x, f x ∂(ν : Measure E))) := by
  let S := insert ν (range μ)
  have hS : IsCompact (closure S) := hμ.isCompact_insert_range.closure
  have hTight := isTightMeasureSet_of_isCompact_closure hS
  have hDiff : Tendsto (fun n => ∫ x, u n x - f x ∂(μ n : Measure E)) atTop (𝓝 (0 : ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < ε / (3 * C) := div_pos hε (by positivity)
    have hTail : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / (3 * C)) := ENNReal.ofReal_pos.mpr hε'
    obtain ⟨K, hK, hSmall⟩ :=
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight) _ hTail
    have hU := (Metric.tendstoUniformlyOn_iff.mp (hLocal K hK)) (ε / 3) (by positivity)
    filter_upwards [hBound, hU] with n hn hU
    let ρ : Measure E := μ n
    let g : E → ℝ := fun x => u n x - f x
    have hg : Integrable g ρ :=
      Integrable.of_bound ((hu n).sub f.continuous.measurable).aestronglyMeasurable C
        (Eventually.of_forall hn)
    have hIn : ‖∫ x in K, g x ∂ρ‖ ≤ ε / 3 := by
      refine (norm_setIntegral_le_of_norm_le_const (C := ε / 3) (measure_lt_top ρ K) ?_).trans ?_
      · intro x hx
        change ‖u n x - f x‖ ≤ ε / 3
        have hNear : ‖u n x - f x‖ < ε / 3 := by
          simpa only [dist_comm (f x) (u n x), dist_eq_norm] using hU x hx
        exact hNear.le
      · calc
          _ ≤ ε / 3 * ρ.real univ :=
            mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ K)) (by positivity)
          _ = _ := by simp [ρ]
    have hOut : ‖∫ x in Kᶜ, g x ∂ρ‖ ≤ ε / 3 := by
      have hρS : ρ ∈ {((p : ProbabilityMeasure E) : Measure E) | p ∈ S} :=
        ⟨μ n, mem_insert_of_mem _ (mem_range_self _), rfl⟩
      have hρ : ρ.real Kᶜ ≤ ε / (3 * C) := by
        simpa only [measureReal_def, ENNReal.toReal_ofReal hε'.le] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hSmall ρ hρS)
      calc
        _ ≤ C * ρ.real Kᶜ :=
          norm_setIntegral_le_of_norm_le_const (measure_lt_top ρ _) (fun x _ => hn x)
        _ ≤ C * (ε / (3 * C)) := mul_le_mul_of_nonneg_left hρ hC.le
        _ = _ := by field_simp [hC.ne']
    change dist (∫ x, g x ∂ρ) 0 < ε
    rw [dist_zero_right, ← integral_add_compl hK.isClosed.measurableSet hg]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hFixed := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ f
  have hSum := hDiff.add hFixed
  rw [zero_add] at hSum
  apply hSum.congr'
  filter_upwards [hBound] with n hn
  have huInt : Integrable (u n) (μ n : Measure E) := by
    apply Integrable.of_bound (hu n).aestronglyMeasurable (C + ‖f‖)
    filter_upwards with x
    calc
      ‖u n x‖ = ‖(u n x - f x) + f x‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hn x) (f.norm_coe_le_norm x))
  have hfInt : Integrable f (μ n : Measure E) :=
    Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
      (Eventually.of_forall f.norm_coe_le_norm)
  rw [integral_sub huInt hfInt, sub_add_cancel]

end WP.V5.Brownian.BC
