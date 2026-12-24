import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOrbifoldChartMeasure
import Mathlib.MeasureTheory.Constructions.Pi

/-! The actual labeled three-holed sphere has the original zero-dimensional
Fenchel–Nielsen mass and its exact orbifold stabilizer factor. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Local.BorderedWP

open MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane ENNReal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.Statements WP.V5.Local.WPSource

private theorem pants_positive_coordinate_mass :
    positiveCoordinateMeasure 0 3 univ = 1 := by
  let I := Fin (pantsDimension 0 3)
  let : IsEmpty I := by
    change IsEmpty (Fin (pantsDimension 0 3))
    rw [show pantsDimension 0 3 = 0 by decide]
    infer_instance
  have hPi : (volume : Measure (I → ℝ)) univ = 1 := by
    rw [volume_pi, Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty]
  have hVol : (volume : Measure (FNCoordinateSpace 0 3)) univ = 1 := by
    change ((volume : Measure (I → ℝ)).prod (volume : Measure (I → ℝ))) univ = 1
    rw [← univ_prod_univ, Measure.prod_prod, hPi, one_mul]
  have hCone : fnPositiveCone 0 3 = univ := by
    apply eq_univ_of_forall
    intro x i
    exact isEmptyElim i
  have h := congrArg (fun μ : Measure (FNCoordinateSpace 0 3) => μ univ)
    (positiveCoordinateMeasure_map 0 3)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at h
  exact h.trans (by rw [hCone, Measure.restrict_univ, hVol])

/-- The total mass of the actual labeled pants chart is its exact
stabilizer weight at the unique marked representative. -/
theorem actual_pants_orbifold_mass
    {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val 3} {D : ReferencePants R P 0}
    {L : Fin 3 → ℝ} (F : ClassicalFNCoordinates D L)
    {M : GeometricMarkingGroup P} {B : InversePrecompositionAction P L M}
    {ν : Measure (Moduli P L)} (O : OrbifoldMeasureCharts P F M B ν) :
    ν univ = (Nat.card (actualStabilizer P L B (O.centre 0)) : ℝ≥0∞)⁻¹ := by
  have : IsEmpty (Fin (pantsDimension 0 3)) := by
    rw [show pantsDimension 0 3 = 0 by decide]
    infer_instance
  have : Subsingleton (FNCoordinateSpace 0 3) := by unfold FNCoordinateSpace; infer_instance
  have : Subsingleton (MarkedClass P L) :=
    ⟨fun x y => F.chart.injective (Subsingleton.elim (F.chart x) (F.chart y))⟩
  have hU : O.domain 0 = univ := eq_univ_of_forall fun x =>
    (Subsingleton.elim (O.centre 0) x) ▸ O.centre_mem 0
  have hForget : Function.Surjective (forgetMarking P L) := by
    intro y
    obtain ⟨r,rfl⟩ := Quot.exists_rep y
    exact ⟨toMarkedClass r,rfl⟩
  have hImage : forgetMarking P L '' O.domain 0 = univ := by
    rw [hU, image_univ, hForget.range_eq]
  have hMarked : markedFNMeasure F univ = 1 := by
    rw [markedFNMeasure, Measure.map_apply F.chart.symm.continuous.measurable
      MeasurableSet.univ, preimage_univ, pants_positive_coordinate_mass]
  have hMeasure := congrArg (fun μ : Measure (Moduli P L) => μ univ) (O.measure_eq 0)
  change ν.restrict (forgetMarking P L '' O.domain 0) univ =
    (((Nat.card (actualStabilizer P L B (O.centre 0)) : ℝ≥0∞)⁻¹) •
      ((markedFNMeasure F).restrict (O.domain 0)).map (forgetMarking P L)) univ at hMeasure
  rw [hImage, hU, Measure.restrict_univ, Measure.restrict_univ, Measure.smul_apply,
    Measure.map_apply (measurable_forgetMarking P L) MeasurableSet.univ, preimage_univ,
    hMarked, smul_eq_mul, mul_one] at hMeasure
  exact hMeasure

end WP.V5.Local.BorderedWP
