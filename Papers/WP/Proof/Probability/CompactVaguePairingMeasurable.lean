import Papers.WP.Proof.Probability.PointMeasureDefinitions
import Mathlib.MeasureTheory.Integral.Regular
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Measurable evaluations for the compact-test vague topology

The measurable structure below is the Borel structure of the actual induced
vague topology, rather than an assumed count-generated measurable structure.
-/

noncomputable section

namespace WP.Probability

open MeasureTheory Filter Set
open scoped _root_.Topology CompactlySupported ENNReal NNReal

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

private theorem compactTest_continuous (f : C_c(E, ℝ)) :
    Continuous (fun ξ : PointMeasure E => ∫ x, f x ∂ξ.toMeasure) := by
  have h : Continuous (fun ξ : PointMeasure E =>
      fun g : C_c(E, ℝ) => ∫ x, g x ∂ξ.toMeasure) := continuous_induced_dom
  exact (continuous_apply f).comp h

variable [BorelSpace E] [T2Space E] [LocallyCompactSpace E]

/-- Compact-set evaluation is upper semicontinuous for the genuine vague topology. -/
theorem pointMeasure_compact_eval_upperSemicontinuous
    {K : Set E} (hK : IsCompact K) :
    UpperSemicontinuous (fun ξ : PointMeasure E => ξ.toMeasure K) := by
  have he (ξ : PointMeasure E) := hK.measure_eq_biInf_integral_hasCompactSupport ξ.toMeasure
  simp_rw [he]
  apply upperSemicontinuous_iInf
  intro f
  apply upperSemicontinuous_iInf
  intro hf
  apply upperSemicontinuous_iInf
  intro hc
  apply upperSemicontinuous_iInf
  intro _
  apply upperSemicontinuous_iInf
  intro _
  exact (ENNReal.continuous_ofReal.comp (compactTest_continuous ⟨⟨f, hf⟩, hc⟩)).upperSemicontinuous

/-- Compact-set evaluation is Borel measurable. -/
theorem pointMeasure_compact_eval_measurable {K : Set E} (hK : IsCompact K) :
    Measurable (fun ξ : PointMeasure E => ξ.toMeasure K) :=
  (pointMeasure_compact_eval_upperSemicontinuous hK).measurable

/-- Restriction to a compact set gives a measurable family of finite measures. -/
theorem pointMeasure_restrict_compact_measurable {K : Set E} (hK : IsCompact K) :
    Measurable (fun ξ : PointMeasure E => ξ.toMeasure.restrict K) := by
  let (ξ : PointMeasure E) : IsFiniteMeasure (ξ.toMeasure.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  apply Measurable.measure_of_isPiSystem
    (S := {s : Set E | IsClosed s})
  · rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_isClosed]
  · exact isPiSystem_isClosed
  · intro s hs
    simp_rw [Measure.restrict_apply hs.measurableSet]
    exact pointMeasure_compact_eval_measurable (hK.inter_left hs)
  · simpa only [Measure.restrict_apply_univ] using pointMeasure_compact_eval_measurable hK

variable [SecondCountableTopology E]

/-- The underlying measure is measurable for the Borel structure of the
compact-test vague topology. -/
theorem pointMeasure_toMeasure_measurable :
    Measurable (PointMeasure.toMeasure : PointMeasure E → Measure E) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hm (n : ℕ) : Measurable (fun ξ : PointMeasure E =>
      ξ.toMeasure (s ∩ compactCovering E n)) := by
    have h := (Measure.measurable_coe hs).comp
      (pointMeasure_restrict_compact_measurable (isCompact_compactCovering E n))
    simpa only [Function.comp_def, Measure.restrict_apply hs] using h
  have he (ξ : PointMeasure E) : ξ.toMeasure s =
      ⨆ n : ℕ, ξ.toMeasure (s ∩ compactCovering E n) := by
    rw [← Monotone.measure_iUnion (fun i j hij =>
      inter_subset_inter_right s (compactCovering_subset E hij))]
    rw [← inter_iUnion, iUnion_compactCovering, inter_univ]
  simp_rw [he]
  exact Measurable.iSup hm

/-- Every Borel-set evaluation of a point measure is measurable. -/
theorem pointMeasure_borel_eval_measurable {s : Set E} (hs : MeasurableSet s) :
    Measurable (fun ξ : PointMeasure E => ξ.toMeasure s) :=
  (Measure.measurable_coe hs).comp pointMeasure_toMeasure_measurable

/-- Genuine Borel measurability of relatively compact point counts. -/
theorem pointMeasure_vague_count_measurable (B : RelCompactBorelWindow E) :
    Measurable (fun ξ : PointMeasure E => ξ.count E B) := by
  have h := (pointMeasure_borel_eval_measurable B.measurableSet).ennreal_toReal.nat_floor
  have he (ξ : PointMeasure E) : ⌊(ξ.toMeasure B.carrier).toReal⌋₊ = ξ.count E B := by
    rw [PointMeasure.count_spec]
    simp
  simpa only [he] using h

/-- Pairing with any measurable real function is measurable on the true
vague-Borel point-measure space. In particular this applies to every bounded,
compactly supported Borel test in the stage-two mapping interface. -/
theorem pointMeasure_integral_measurable {h : E → ℝ} (hh : Measurable h) :
    Measurable (fun ξ : PointMeasure E => ∫ x, h x ∂ξ.toMeasure) := by
  let κ : ProbabilityTheory.Kernel (PointMeasure E) E :=
    ⟨PointMeasure.toMeasure, pointMeasure_toMeasure_measurable⟩
  exact (hh.stronglyMeasurable.integral_kernel (κ := κ)).measurable

end WP.Probability
