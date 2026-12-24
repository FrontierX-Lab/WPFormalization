import Papers.WP.Proof.Critical.ShortConfigurationRecordingEmbedded
import Mathlib.MeasureTheory.Measure.Hausdorff

noncomputable section
set_option autoImplicit false
universe u v w
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.Stage1.GraphHausdorffLength
open WP.Critical.ShortConfiguration WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

/-- Literal one-dimensional Hausdorff measure of the REAL finite network,
bounded by its original physical parameter durations. Repeated vertices
and loops do not cause any overcounting premise. -/
theorem network_hausdorff_one_le_total_duration
    {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (N : EmbeddedNetwork.{u,v} X) :
    (Measure.hausdorffMeasure 1 : Measure X) N.support ≤
      ENNReal.ofReal (∑ e : N.Edge, (N.finish e - N.start e)) := by
  classical
  have he (e : N.Edge) :
      (Measure.hausdorffMeasure 1 : Measure X) (N.curve e '' Icc (N.start e) (N.finish e)) ≤
        ENNReal.ofReal (N.finish e - N.start e) := by
    have h := (N.lipschitz e).hausdorffMeasure_image_le (d := 1) (by norm_num)
      (Icc (N.start e) (N.finish e))
    simpa only [ENNReal.coe_one,ENNReal.one_rpow,one_mul,hausdorffMeasure_real,Real.volume_Icc] using h
  calc
    _ ≤ ∑ e : N.Edge, (Measure.hausdorffMeasure 1 : Measure X)
        (N.curve e '' Icc (N.start e) (N.finish e)) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ e : N.Edge, ENNReal.ofReal (N.finish e - N.start e) := Finset.sum_le_sum (fun e _ => he e)
    _ = _ := (ENNReal.ofReal_sum_of_nonneg (fun e _ => sub_nonneg.mpr (N.interval_pos e).le)).symm

/-- This trace estimate uses the actual primitive and its one-period
parametrization ON its real domain. No global completeness of a partial
bordered source or simple-curve assumption is imposed. -/
theorem primitive_trace_hausdorff_one_le_period (B : BorderedGeometry.{u,v})
    (γ : B.curves.Primitive) :
    (Measure.hausdorffMeasure 1 : Measure B.surface.Point) (B.curves.trace γ) ≤
      ENNReal.ofReal (B.curves.length γ) := by
  have htrace : B.curves.trace γ = curveParam B γ '' Icc 0 (B.curves.length γ) := by
    ext p
    constructor
    · intro hp
      obtain ⟨t,ht,he⟩ := trace_has_period_parameter B γ p hp
      exact ⟨t,⟨ht.1,ht.2.le⟩,he⟩
    · rintro ⟨t,_ht,rfl⟩
      exact ⟨(B.curves.representative γ).axis t,mem_range_self t,rfl⟩
  rw [htrace]
  have h := (curveParam_lipschitz B γ).hausdorffMeasure_image_le (d := 1) (by norm_num)
    (Icc 0 (B.curves.length γ))
  simpa only [ENNReal.coe_one,ENNReal.one_rpow,one_mul,hausdorffMeasure_real,Real.volume_Icc,sub_zero] using h

/-- A finite family of original primitive traces obeys the SAME physical
period budget, without assumptions of simplicity, disjointness or injectivity. -/
theorem finite_primitive_carrier_hausdorff_one_le_total_period
    (B : BorderedGeometry.{u,v}) {ι : Type w} [Fintype ι]
    (γ : ι → B.curves.Primitive) :
    (Measure.hausdorffMeasure 1 : Measure B.surface.Point) (⋃ i, B.curves.trace (γ i)) ≤
      ENNReal.ofReal (∑ i, B.curves.length (γ i)) := by
  classical
  calc
    _ ≤ ∑ i, (Measure.hausdorffMeasure 1 : Measure B.surface.Point) (B.curves.trace (γ i)) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ i, ENNReal.ofReal (B.curves.length (γ i)) :=
      Finset.sum_le_sum (fun i _ => primitive_trace_hausdorff_one_le_period B (γ i))
    _ = _ := (ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      (B.curves.representative (γ i)).period_pos.le)).symm

end WP.V5.Stage1.GraphHausdorffLength
