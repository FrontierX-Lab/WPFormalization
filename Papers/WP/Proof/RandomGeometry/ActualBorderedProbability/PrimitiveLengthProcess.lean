import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.PrimitiveLengthMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! The original physical primitive geodesic point measure is measurable
on actual WP moduli for the full Borel evaluation structure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENat ENNReal

namespace WP.V5.Local.BorderedWP

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (L : Fin n → ℝ)

theorem actualPrimitiveLengthMeasure_isLocallyFinite (x : Moduli P L) :
    IsLocallyFiniteMeasure (actualPrimitiveLengthMeasure P L x) := by
  constructor
  intro t
  refine ⟨Iio (t + 1), Iio_mem_nhds (lt_add_one t), ?_⟩
  exact actualPrimitiveLengthMeasure_lt_top P L x _ measurableSet_Iio
    ⟨t + 1, fun _ h => le_of_lt h⟩

private theorem measurable_actual_primitive_length_eval_open (I : Set ℝ) (hI : IsOpen I) :
    Measurable (fun x : Moduli P L => actualPrimitiveLengthMeasure P L x I) := by
  simp_rw [actualPrimitiveLengthMeasure_apply P L _ I hI.measurableSet]
  exact (measurable_of_countable (fun k : ℕ∞ => (k : ℝ≥0∞))).comp
    (measurable_actualPrimitiveLengthCount P L I hI)

private theorem measurable_actual_primitive_length_eval_bounded
    (V : Set ℝ) (hV : IsOpen V) (hFinite : BddAbove V) (I : Set ℝ) (hI : MeasurableSet I) :
    Measurable (fun x : Moduli P L => actualPrimitiveLengthMeasure P L x (I ∩ V)) := by
  refine MeasurableSet.induction_on_open
    (C := fun U _ => Measurable (fun x : Moduli P L => actualPrimitiveLengthMeasure P L x (U ∩ V)))
    (fun U hU => measurable_actual_primitive_length_eval_open P L _ (hU.inter hV))
    ?_ ?_ I hI
  · intro U hU hEval
    have hSet : Uᶜ ∩ V = V \ (U ∩ V) := by
      ext t
      simp only [mem_inter_iff, mem_compl_iff, mem_sdiff]
      tauto
    have hDiff (x : Moduli P L) : actualPrimitiveLengthMeasure P L x (V \ (U ∩ V)) =
        actualPrimitiveLengthMeasure P L x V - actualPrimitiveLengthMeasure P L x (U ∩ V) :=
      measure_sdiff inter_subset_right ((hU.inter hV.measurableSet).nullMeasurableSet)
        ((lt_of_le_of_lt (measure_mono inter_subset_right)
          (actualPrimitiveLengthMeasure_lt_top P L x V hV.measurableSet hFinite)).ne)
    simp_rw [hSet, hDiff]
    exact (measurable_actual_primitive_length_eval_open P L V hV).sub hEval
  · intro U hDis hU hEval
    rw [iUnion_inter]
    have hDis' : Pairwise (fun i j => Disjoint (U i ∩ V) (U j ∩ V)) := fun i j hij =>
      (hDis hij).mono inter_subset_left inter_subset_left
    simp_rw [measure_iUnion hDis' (fun i => (hU i).inter hV.measurableSet)]
    exact Measurable.tsum hEval

/-- The measurable point process carries all Borel evaluations of the
physical primitive length counting measure. -/
theorem measurable_actualPrimitiveLengthMeasure :
    Measurable (actualPrimitiveLengthMeasure P L) := by
  apply Measure.measurable_of_measurable_coe
  intro I hI
  let V (k : ℕ) : Set ℝ := Iio k
  have hMono : Monotone (fun k => I ∩ V k) := fun i j hij =>
    inter_subset_inter_right I (Iio_subset_Iio (by exact_mod_cast hij))
  have hUnion : (⋃ k, I ∩ V k) = I := by
    ext t
    constructor
    · intro ht
      obtain ⟨k, hk⟩ := mem_iUnion.mp ht
      exact hk.1
    · intro ht
      obtain ⟨k, hk⟩ := exists_nat_gt t
      exact mem_iUnion.mpr ⟨k, ht, hk⟩
  have hSup (x : Moduli P L) : actualPrimitiveLengthMeasure P L x I =
      ⨆ k : ℕ, actualPrimitiveLengthMeasure P L x (I ∩ V k) := by
    calc
      _ = actualPrimitiveLengthMeasure P L x (⋃ k, I ∩ V k) :=
        congrArg (fun S => actualPrimitiveLengthMeasure P L x S) hUnion.symm
      _ = _ := hMono.measure_iUnion
  simp_rw [hSup]
  exact Measurable.iSup fun k =>
    measurable_actual_primitive_length_eval_bounded P L (V k) isOpen_Iio
      ⟨k, fun _ h => le_of_lt h⟩ I hI

/-- The primitive geodesic point process has a probability law under the
same original WP measure and its exact finite-mass orbifold normalization. -/
theorem actual_primitive_length_process_probability
    {g : ℕ} {D : ReferencePants R P g} {F : ClassicalFNCoordinates D L}
    {M : WPSource.GeometricMarkingGroup P} {B : InversePrecompositionAction P L M}
    {ν : Measure (Moduli P L)} (O : OrbifoldMeasureCharts P F M B ν) (hFinite : ν univ ≠ ⊤) :
    IsProbabilityMeasure (((ν univ)⁻¹ • ν).map (actualPrimitiveLengthMeasure P L)) := by
  let : IsProbabilityMeasure ((ν univ)⁻¹ • ν) :=
    orbifoldMeasureCharts_normalized_probability O hFinite
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_actualPrimitiveLengthMeasure P L).aemeasurable).mpr inferInstance

end WP.V5.Local.BorderedWP
