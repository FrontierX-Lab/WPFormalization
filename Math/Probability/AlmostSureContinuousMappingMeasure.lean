import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Almost surely continuous mapping of probability measures

The closed-set form of the Portmanteau theorem proves the continuous mapping theorem
when the map is continuous only almost everywhere for the limiting measure.
-/

noncomputable section

namespace WP.Probability

open MeasureTheory Filter Set TopologicalSpace
open scoped _root_.Topology

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- At a continuity point, taking the closure of the inverse image of a closed set
does not add a new point. -/
theorem mem_preimage_of_mem_closure_preimage_of_continuousAt
    {f : E → F} {s : Set F} (hs : IsClosed s) {x : E}
    (hf : ContinuousAt f x) (hx : x ∈ closure (f ⁻¹' s)) : x ∈ f ⁻¹' s := by
  have himage : f x ∈ closure (f '' (f ⁻¹' s)) := mem_closure_image hf hx
  have hs' : f x ∈ closure s := closure_mono (image_preimage_subset f s) himage
  change f x ∈ s
  simpa only [hs.closure_eq] using hs'

/-- Under almost everywhere continuity, closing an inverse image of a closed set
does not change it up to a null set. -/
theorem closure_preimage_ae_eq_of_ae_continuous
    [MeasurableSpace E] {μ : Measure E} {f : E → F}
    (hf : ∀ᵐ x ∂μ, ContinuousAt f x) {s : Set F} (hs : IsClosed s) :
    closure (f ⁻¹' s) =ᵐ[μ] f ⁻¹' s := by
  filter_upwards [hf] with x hx
  exact propext ⟨mem_preimage_of_mem_closure_preimage_of_continuousAt hs hx,
    fun h => subset_closure h⟩

/-- The continuous mapping theorem for a measurable map whose discontinuity set
has zero measure under the weak limit. The source spaces need only admit the
closed-set approximation used by the Portmanteau theorem. -/
theorem probabilityMeasure_tendsto_map_of_ae_continuous
    [MeasurableSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    [MeasurableSpace F] [OpensMeasurableSpace F]
    {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E} {f : E → F}
    (hlim : Tendsto μs L (𝓝 μ)) (hf : Measurable f)
    (hcont : ∀ᵐ x ∂(μ : Measure E), ContinuousAt f x) :
    Tendsto (fun i => (μs i).map f) L (𝓝 (μ.map f)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro s hs
  simp_rw [ProbabilityMeasure.map_apply' _ hf.aemeasurable hs.measurableSet]
  calc
    limsup (fun i => (μs i : Measure E) (f ⁻¹' s)) L
        ≤ limsup (fun i => (μs i : Measure E) (closure (f ⁻¹' s))) L :=
      limsup_le_limsup (Eventually.of_forall fun _ => measure_mono subset_closure)
    _ ≤ (μ : Measure E) (closure (f ⁻¹' s)) :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim isClosed_closure
    _ = (μ : Measure E) (f ⁻¹' s) :=
      measure_congr (closure_preimage_ae_eq_of_ae_continuous hcont hs)

end WP.Probability
