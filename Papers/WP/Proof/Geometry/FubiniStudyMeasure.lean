import Papers.WP.Proof.Geometry.FubiniStudyDensity
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Compactification.OnePoint.Basic

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace WP.Geometry.FubiniStudy

/-- The actual planar measure with the concrete smooth area density. -/
def planarFSMeasure : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal (fsDensity z))

theorem planarFSMeasure_univ : planarFSMeasure univ = 1 := by
  rw [planarFSMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal fsDensity_integrable
      (Filter.Eventually.of_forall fun z => (fsDensity_pos z).le), integral_fsDensity]
  simp

instance planarFSMeasure_isProbabilityMeasure : IsProbabilityMeasure planarFSMeasure :=
  ⟨planarFSMeasure_univ⟩

/-- Use the actual compactification topology's Borel sigma algebra. -/
scoped instance instMeasurableSpaceOnePointComplex_wPFormalization : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)

scoped instance instBorelSpaceOnePointComplex_wPFormalization : BorelSpace (OnePoint ℂ) := ⟨rfl⟩

open scoped WP.Geometry.FubiniStudy

theorem onePoint_some_measurable : Measurable (OnePoint.some : ℂ → OnePoint ℂ) :=
  OnePoint.continuous_coe.measurable

/-- The pushforward to the actual one-point compactification; no mass is added at infinity. -/
def projectiveFSMeasure : Measure (OnePoint ℂ) :=
  Measure.map (OnePoint.some : ℂ → OnePoint ℂ) planarFSMeasure

instance projectiveFSMeasure_isProbabilityMeasure : IsProbabilityMeasure projectiveFSMeasure := by
  constructor
  rw [projectiveFSMeasure, Measure.map_apply onePoint_some_measurable MeasurableSet.univ,
    Set.preimage_univ, planarFSMeasure_univ]

theorem projectiveFSMeasure_infty : projectiveFSMeasure {(OnePoint.infty : OnePoint ℂ)} = 0 := by
  rw [projectiveFSMeasure, Measure.map_apply onePoint_some_measurable (measurableSet_singleton _)]
  have h : (OnePoint.some : ℂ → OnePoint ℂ) ⁻¹' {(OnePoint.infty : OnePoint ℂ)} = ∅ := by
    ext z
    simp
  rw [h, measure_empty]

end WP.Geometry.FubiniStudy
