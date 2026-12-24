import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Differentiable images from a smaller real dimension are null for every
measure absolutely continuous with respect to the target additive Haar measure. -/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal MeasureTheory

namespace WP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- A differentiable map from a smaller real dimension has null image on
its entire differentiability set. The set need not itself be measurable. -/
theorem measure_image_eq_zero_of_differentiableOn_of_finrank_lt
    {f : E → F} {s : Set E} (hf : DifferentiableOn ℝ f s)
    (hd : Module.finrank ℝ E < Module.finrank ℝ F)
    (μ ν : Measure F) [Measure.IsAddHaarMeasure ν] (hμ : μ ≪ ν) : μ (f '' s) = 0 := by
  let d : ℝ≥0 := Module.finrank ℝ F
  let : Measure.IsAddHaarMeasure (Measure.hausdorffMeasure (Module.finrank ℝ F : ℝ)) :=
    _root_.MeasureTheory.isAddHaarMeasure_hausdorffMeasure
  have hν' : ν ≪ Measure.hausdorffMeasure (Module.finrank ℝ F : ℝ) :=
    Measure.absolutelyContinuous_isAddHaarMeasure ν _
  have hν : ν ≪ Measure.hausdorffMeasure (d : ℝ) := by
    simpa only [d, NNReal.coe_natCast] using hν'
  apply measure_zero_of_dimH_lt (d := d) (hμ.trans hν)
  calc
    dimH (f '' s) ≤ dimH s := hf.dimH_image_le
    _ ≤ dimH (univ : Set E) := dimH_mono (subset_univ _)
    _ = (Module.finrank ℝ E : ℝ≥0∞) := Real.dimH_univ_eq_finrank E
    _ < (d : ℝ≥0∞) := by simpa [d] using (Nat.cast_lt.mpr hd :
      (Module.finrank ℝ E : ℝ≥0∞) < Module.finrank ℝ F)

end WP
