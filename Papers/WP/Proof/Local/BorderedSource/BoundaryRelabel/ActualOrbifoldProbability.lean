import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOrbifoldChartMeasure
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Positivity comes from a genuine FN chart with its original finite
isotropy. Finite actual WP volume then gives the normalized probability. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.BorderedWP

open MeasureTheory Set
open scoped ENNReal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.Statements WP.V5.Local.WPSource

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g} {L : Fin n → ℝ} {F : ClassicalFNCoordinates D L}

/-- Every nonempty open marked chart has positive original FN measure. -/
theorem markedFNMeasure_open_pos {U : Set (MarkedClass P L)}
    (hOpen : IsOpen U) (hNonempty : U.Nonempty) : 0 < markedFNMeasure F U := by
  let V : Set (PositiveFNDomain g n) := F.chart.symm ⁻¹' U
  let f : PositiveFNDomain g n → FNCoordinateSpace g n := Subtype.val
  have hV : IsOpen V := F.chart.symm.continuous.isOpen_preimage U hOpen
  have hImage : IsOpen (f '' V) := (fnPositiveCone_open g n).isOpenMap_subtype_val _ hV
  have hf : MeasurableEmbedding f :=
    MeasurableEmbedding.subtype_coe (fnPositiveCone_open g n).measurableSet
  rw [markedFNMeasure, Measure.map_apply F.chart.symm.continuous.measurable hOpen.measurableSet]
  change 0 < positiveCoordinateMeasure g n V
  have hSubset : f '' V ⊆ fnPositiveCone g n := by
    rintro _ ⟨v,_,rfl⟩
    exact v.property
  rw [← preimage_image_eq V hf.injective,
    ← Measure.map_apply hf.measurable hImage.measurableSet, positiveCoordinateMeasure_map,
    Measure.restrict_apply hImage.measurableSet,
    inter_eq_left.mpr hSubset]
  obtain ⟨x,hx⟩ := hNonempty
  exact hImage.measure_pos volume ⟨f (F.chart x),F.chart x,by simpa [V] using hx,rfl⟩

variable {M : GeometricMarkingGroup P} {B : InversePrecompositionAction P L M}
  {ν : Measure (Moduli P L)}

/-- The original actual orbifold measure has positive mass on each
genuine nonempty chart image. -/
theorem orbifoldMeasureCharts_image_pos (O : OrbifoldMeasureCharts P F M B ν) (i : ℕ) :
    0 < ν (forgetMarking P L '' O.domain i) := by
  have hCard : (Nat.card (actualStabilizer P L B (O.centre i)) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  have hMarked := markedFNMeasure_open_pos (F := F) (O.domain_open i) ⟨_,O.centre_mem i⟩
  have h := congrArg (fun μ : Measure (Moduli P L) => μ univ) (O.measure_eq i)
  change ν.restrict (forgetMarking P L '' O.domain i) univ =
    (((Nat.card (actualStabilizer P L B (O.centre i)) : ℝ≥0∞)⁻¹) •
      ((markedFNMeasure F).restrict (O.domain i)).map (forgetMarking P L)) univ at h
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.smul_apply,
    Measure.map_apply (measurable_forgetMarking P L) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul] at h
  rw [h]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hCard) hMarked.ne'

/-- Normalization of the same finite actual orbifold measure yields a
probability on the original fixed boundary-length moduli space. -/
theorem orbifoldMeasureCharts_normalized_probability
    (O : OrbifoldMeasureCharts P F M B ν) (hFinite : ν univ ≠ ⊤) :
    IsProbabilityMeasure ((ν univ)⁻¹ • ν) := by
  have hNonzero : ν univ ≠ 0 :=
    ((orbifoldMeasureCharts_image_pos O 0).trans_le (measure_mono (subset_univ _))).ne'
  apply isProbabilityMeasure_iff.mpr
  simp only [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hNonzero hFinite

end WP.V5.Local.BorderedWP
