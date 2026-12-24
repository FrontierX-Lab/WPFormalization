import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Passage from the masses in a fixed countable Borel chart cover to
the mass on the entire space. The majorant bounds the disjoint chart
masses after whatever normalization is used in each parameter. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.GenuineChildCut

variable {X T : Type*} [MeasurableSpace X]

/-- A finite reference measure gives vanishing mass to the union of
the disjoint chart pieces whose index tends to infinity. -/
theorem actualWP_countable_chart_tail_tendsto (μ : Measure X) [IsFiniteMeasure μ]
    (U : ℕ → Set X) (hU : ∀ n, MeasurableSet (U n)) :
    Tendsto (fun n => μ (⋃ j ≥ n, disjointed U j)) atTop (𝓝 0) := by
  exact tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint
    (fun n => (MeasurableSet.disjointed hU n).nullMeasurableSet) (disjoint_disjointed U)

/-- Local limits imply convergence of the full mass if the normalized
chart masses have one summable majorant near the given parameter. -/
theorem actualWP_countable_chart_mass_tendsto (U : ℕ → Set X)
    (hU : ∀ n, MeasurableSet (U n)) (hcover : (⋃ n, U n) = univ)
    {l : Filter T} [l.IsCountablyGenerated] (ν : T → Measure X) (μ : Measure X)
    (bound : ℕ → ℝ≥0∞) (hbound : ∑' n, bound n ≠ ∞)
    (hdom : ∀ᶠ t in l, ∀ n, ν t (disjointed U n) ≤ bound n)
    (hlocal : ∀ n, Tendsto (fun t => ν t (disjointed U n)) l (𝓝 (μ (disjointed U n)))) :
    Tendsto (fun t => ν t univ) l (𝓝 (μ univ)) := by
  have hSum (m : Measure X) : (∑' n, m (disjointed U n)) = m univ := by
    rw [← measure_iUnion (disjoint_disjointed U) (MeasurableSet.disjointed hU),
      iUnion_disjointed, hcover]
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := Measure.count) bound
    (Filter.Eventually.of_forall fun t => measurable_of_countable (fun n => ν t (disjointed U n)))
    (hdom.mono fun _ ht => ae_of_all _ ht) (by simpa only [lintegral_count] using hbound)
    (ae_of_all _ hlocal)
  simpa only [lintegral_count, hSum] using h

end WP.V5.GenuineChildCut
