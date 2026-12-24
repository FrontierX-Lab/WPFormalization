import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Transfer weak convergence by comparing probabilities of separated
events. No joint construction of the two random paths is needed. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

namespace WP.V5.Brownian.BC.FiniteForestCoding

theorem transfer_closed_bounds {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P Q : ℕ → ProbabilityMeasure E) (μ : ProbabilityMeasure E)
    (hQ : Tendsto Q atTop (𝓝 μ))
    (h : ∀ (F : Set E), IsClosed F → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      (P k : Measure E).real F ≤ (Q k : Measure E).real (cthickening ε F) + 3 * ε) :
    Tendsto P atTop (𝓝 μ) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  have hL := tendsto_measure_cthickening_of_isClosed (μ := (μ : Measure E))
    ⟨1,one_pos,measure_ne_top _ _⟩ hF
  have hE : Tendsto (fun ε : ℝ => ENNReal.ofReal (3 * ε)) (𝓝 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_id (α := ℝ) (x := 𝓝 (0 : ℝ)) |>.const_mul 3)
  have hLim := (hL.add hE).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [add_zero] at hLim
  apply ge_of_tendsto hLim
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  have hu := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ
    (isClosed_cthickening (δ := ε) (E := F))
  refine le_trans (b := limsup (fun k => (Q k : Measure E) (cthickening ε F) +
      ENNReal.ofReal (3 * ε)) atTop) (limsup_le_limsup ?_) ?_
  · filter_upwards [h F hF ε hε] with k hk
    have hv := ENNReal.ofReal_le_ofReal hk
    rw [ENNReal.ofReal_add measureReal_nonneg (mul_nonneg (by norm_num) (le_of_lt hε))] at hv
    simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hv
    exact hv
  · rw [limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
    exact add_le_add_left hu _

end WP.V5.Brownian.BC.FiniteForestCoding
