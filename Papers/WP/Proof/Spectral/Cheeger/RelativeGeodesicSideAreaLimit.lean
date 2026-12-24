import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-! Continuity of the two side areas when the partition changes only in
neighborhoods shrinking to a null interface. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.Spectral.RelativeGeodesic

private theorem measure_toReal_le_add_of_sdiff_subset
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {A B U : Set X} (h : A \ B ⊆ U) :
    (μ A).toReal ≤ (μ B).toReal + (μ U).toReal := by
  have hsub : A ⊆ B ∪ U := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · exact Or.inr (h ⟨hx, hxB⟩)
  have hle : μ A ≤ μ B + μ U :=
    (measure_mono hsub).trans (measure_union_le B U)
  have hB : μ B ≠ ∞ := measure_ne_top _ _
  have hU : μ U ≠ ∞ := measure_ne_top _ _
  simpa only [ENNReal.toReal_add hB hU] using
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hB, hU⟩) hle)

/-- A change supported in decreasing neighborhoods of a null set cannot
alter the limiting area of the side. The sets `A n` need no monotonicity. -/
theorem side_area_tendsto_of_decreasing_neighborhoods
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {A U : ℕ → Set X} {limit interface : Set X}
    (hU : Antitone U) (hMeas : ∀ n, MeasurableSet (U n))
    (hInter : (⋂ n, U n) ⊆ interface) (hZero : μ interface = 0)
    (hFrom : ∀ n, A n \ limit ⊆ U n) (hTo : ∀ n, limit \ A n ⊆ U n) :
    Tendsto (fun n => (μ (A n)).toReal) atTop (𝓝 (μ limit).toReal) := by
  have hNull : μ (⋂ n, U n) = 0 :=
    le_zero_iff.mp ((measure_mono hInter).trans_eq hZero)
  have hMeasure : Tendsto (fun n => μ (U n)) atTop (𝓝 0) := by
    rw [← hNull]
    exact tendsto_measure_iInter_atTop (fun n => (hMeas n).nullMeasurableSet) hU
      ⟨0, measure_ne_top _ _⟩
  have hReal : Tendsto (fun n => (μ (U n)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp hMeasure
  have hLow : Tendsto (fun n => (μ limit).toReal - (μ (U n)).toReal) atTop
      (𝓝 (μ limit).toReal) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hReal
  have hHigh : Tendsto (fun n => (μ limit).toReal + (μ (U n)).toReal) atTop
      (𝓝 (μ limit).toReal) := by
    simpa only [add_zero] using tendsto_const_nhds.add hReal
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hHigh
    (Eventually.of_forall fun n =>
      (sub_le_iff_le_add).mpr (measure_toReal_le_add_of_sdiff_subset (hTo n)))
    (Eventually.of_forall fun n => measure_toReal_le_add_of_sdiff_subset (hFrom n))

/-- For a closed null interface, shrinking metric neighborhoods provide
the neighborhoods in the area convergence criterion. -/
theorem side_area_tendsto_of_closed_metric_interface
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : ℕ → Set X} {limit interface : Set X}
    {ε : ℕ → ℝ} (hε : Antitone ε) (hε0 : Tendsto ε atTop (𝓝 0))
    (hClosed : IsClosed interface) (hZero : μ interface = 0)
    (hFrom : ∀ n, A n \ limit ⊆ Metric.cthickening (ε n) interface)
    (hTo : ∀ n, limit \ A n ⊆ Metric.cthickening (ε n) interface) :
    Tendsto (fun n => (μ (A n)).toReal) atTop (𝓝 (μ limit).toReal) := by
  apply side_area_tendsto_of_decreasing_neighborhoods (U := fun n =>
    Metric.cthickening (ε n) interface) (interface := interface) _ _ _ hZero hFrom hTo
  · intro a b hab
    exact Metric.cthickening_mono (hε hab) interface
  · intro n
    exact Metric.isClosed_cthickening.measurableSet
  · have hsub : (⋂ n, Metric.cthickening (ε n) interface) ⊆ closure interface := by
      rw [Metric.closure_eq_iInter_cthickening]
      refine subset_iInter fun δ => subset_iInter fun hδ => ?_
      obtain ⟨n, hn⟩ := (hε0.eventually_lt_const hδ).exists
      exact (iInter_subset (fun n => Metric.cthickening (ε n) interface) n).trans
        (Metric.cthickening_mono hn.le interface)
    simpa only [hClosed.closure_eq] using hsub

/-- Apply continuity of the minimum to the two areas in a partition of
fixed total area. This is the limit of the smaller areas in M.1. -/
theorem smaller_side_area_tendsto {ι : Type*} {l : Filter ι} {A : ι → ℝ}
    {limit total : ℝ} (h : Tendsto A l (𝓝 limit)) :
    Tendsto (fun i => min (A i) (total - A i)) l (𝓝 (min limit (total - limit))) :=
  h.min (tendsto_const_nhds.sub h)

end WP.Spectral.RelativeGeodesic
