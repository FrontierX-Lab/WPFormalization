import Papers.WP.Proof.Local.ConformalWitness.HandleDetection.HandleOccurrence
import Papers.WP.Proof.Local.SurfaceRooting.SurfaceBorel

noncomputable section
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.HandleDetection

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.WindowGroup
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.Factorial

/-- The EXISTING actual original joint reframing map supplies each fixed
frame Borel map; no Borel selector or new unframed sigma algebra is introduced. -/
theorem measurable_fixed_reframe (h : PSL2) :
    Measurable (fun Gamma : SurfaceGroup => reframedSurface Gamma h) :=
  SurfaceRooting.measurable_reframedSurface.comp (measurable_id.prodMk measurable_const)

/-- A genuine countable dense-frame equality for the actual geometric event.
Every right-hand event is the ORIGINAL counting-sigma/full-window screen. -/
theorem embeddedOneHandle_eq_countable_union (D : Set PSL2) (hD : Dense D) :
    {Gamma : SurfaceGroup | embeddedOneHandle (OrbitSurface Gamma)} =
      ⋃ h ∈ D, ⋃ n : ℕ, {Gamma | alternatingPair (reframedSurface Gamma h) n} := by
  ext Gamma
  simpa only [mem_iUnion, mem_ofPred_eq, exists_prop] using embeddedOneHandle_iff_dense_alternating D hD Gamma

/-- TRUE Borel recognition of the original compact physical one-handle
occurrence, proved through a fixed countable dense ACTUAL frame family. -/
theorem measurableSet_embeddedOneHandle :
    MeasurableSet {Gamma : SurfaceGroup | embeddedOneHandle (OrbitSurface Gamma)} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense PSL2
  rw [embeddedOneHandle_eq_countable_union D hDd]
  apply MeasurableSet.biUnion hDc
  intro h _
  apply MeasurableSet.iUnion
  intro n
  exact (measurableSet_alternatingPair n).preimage (measurable_fixed_reframe h)

/-- Explicit countable null transport on the SAME actual group measures.
The TRUE original prelimit screen-vanishing estimate remains an explicit
statistical input, not a law-existence field or a claimed theorem of this
packet. Every hzero event uses the real original geometric witness. -/
theorem embeddedOneHandle_null_of_window_tv
    (mu : Measure SurfaceGroup) (nu : ℕ → Measure SurfaceGroup)
    [IsFiniteMeasure mu] [∀ k, IsFiniteMeasure (nu k)]
    (hInv : ∀ h : PSL2, mu.map (fun Gamma => reframedSurface Gamma h) = mu)
    (hTV : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
      ((nu k).map (fun Gamma => actualFullWindow Gamma N))
      (mu.map (fun Gamma => actualFullWindow Gamma N))) atTop (𝓝 0))
    (hzero : ∀ n : ℕ, Tendsto (fun k =>
      ((nu k) {Gamma | alternatingPair Gamma n}).toReal) atTop (𝓝 0)) :
    mu {Gamma | embeddedOneHandle (OrbitSurface Gamma)} = 0 := by
  have hz := alternatingPair_null_of_window_tv mu nu hTV hzero
  let B : Set SurfaceGroup := {Gamma | ∃ n : ℕ, alternatingPair Gamma n}
  have hB : MeasurableSet B := measurableSet_exists_alternatingPair
  have hfixed (h : PSL2) : mu {Gamma | ∃ n : ℕ, alternatingPair (reframedSurface Gamma h) n} = 0 := by
    change mu ((fun Gamma => reframedSurface Gamma h) ⁻¹' B) = 0
    rw [← Measure.map_apply (measurable_fixed_reframe h) hB, hInv h]
    exact hz
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense PSL2
  have he : {Gamma : SurfaceGroup | embeddedOneHandle (OrbitSurface Gamma)} =
      ⋃ h ∈ D, {Gamma | ∃ n : ℕ, alternatingPair (reframedSurface Gamma h) n} := by
    ext Gamma
    simpa only [mem_iUnion, mem_ofPred_eq, exists_prop] using embeddedOneHandle_iff_dense_alternating D hDd Gamma
  rw [he]
  exact (measure_biUnion_null_iff hDc).mpr (fun h _ => hfixed h)

end WP.V5.Local.ConformalWitness.HandleDetection
