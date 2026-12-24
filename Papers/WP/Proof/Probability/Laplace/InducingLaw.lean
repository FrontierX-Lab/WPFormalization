import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Maps.Basic

noncomputable section
namespace WP.Probability
open MeasureTheory Set Filter Topology
open scoped Topology

/-- Weak convergence of pushforwards through an inducing map reflects weak convergence.
No closed-image condition or tightness premise is needed. -/
theorem probabilityMeasure_tendsto_of_map_isInducing
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    {q : X → Y} (hq : IsInducing q)
    {J : Type*} {L : Filter J} [L.IsCountablyGenerated]
    {μ : J → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (h : Tendsto (fun j => (μ j).map q) L (𝓝 (ν.map q))) :
    Tendsto μ L (𝓝 ν) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  obtain ⟨V, hV, rfl⟩ := hq.isOpen_iff.mp hU
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hV
  simpa only [ProbabilityMeasure.map_apply' _ hq.continuous.measurable.aemeasurable
    hV.measurableSet] using hlim

end WP.Probability
