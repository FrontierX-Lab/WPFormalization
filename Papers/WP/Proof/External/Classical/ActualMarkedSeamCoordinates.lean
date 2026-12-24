import Papers.WP.Proof.External.Classical.ActualSingleSlotCoordinateVolume
import Papers.WP.Proof.External.Classical.ActualMeasuredSeamsOfHolonomy
import Papers.WP.Proof.Local.GenuineCutModuli.ActualChildMarkedChartSection

/-! Use the original fixed-boundary marked FN measure, including mixed
and cusped lengths. One length-twist pair has exactly the strip density. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Local.BorderedWP
open Set MeasureTheory WP.V5.GenuineChildCut
open WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Statements
open WP.External.HyperbolicPacking

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} {L : Fin n → ℝ}
    (F : BorderedWP.ClassicalFNCoordinates D L) (i : Fin (pantsDimension g n))

def seamCoordinates (p : BorderedWP.MarkedClass P L) : ℝ × ℝ :=
  ((F.chart p).val.1 i, (F.chart p).val.2 i)

theorem seamCoordinates_positive (p : BorderedWP.MarkedClass P L) :
    0 < (seamCoordinates F i p).1 := (F.chart p).property i

theorem seamCoordinates_physical (ρ : BorderedWP.MarkedRepresentation P L) :
    (seamCoordinates F i (BorderedWP.toMarkedClass ρ)).1 =
      physicalLength (ρ.val.hom (D.axis i).deck) := F.actualLength ρ i

theorem seamCoordinates_twist {ρ σ : BorderedWP.MarkedRepresentation P L} {t : ℝ}
    (h : BorderedWP.PhysicalTwistRelation D i ρ σ t) :
    seamCoordinates F i (BorderedWP.toMarkedClass σ) =
      ((seamCoordinates F i (BorderedWP.toMarkedClass ρ)).1,
        (seamCoordinates F i (BorderedWP.toMarkedClass ρ)).2 + t) := by
  simp only [seamCoordinates, F.actualTwist ρ σ i t h, ite_true]

theorem seamCoordinates_measure (hd : pantsDimension g n = 1) :
    MeasurePreserving (seamCoordinates F i) (BorderedWP.markedFNMeasure F) positiveSeamPlane := by
  let _ : Unique (Fin (pantsDimension g n)) :=
    { default := i, uniq := fun j => Fin.ext (by omega) }
  have hF : MeasurePreserving F.chart (BorderedWP.markedFNMeasure F)
      (positiveCoordinateMeasure g n) := by
    refine ⟨F.chart.measurable, ?_⟩
    rw [BorderedWP.markedFNMeasure, Measure.map_map F.chart.measurable F.chart.symm.measurable,
      Homeomorph.self_comp_symm, Measure.map_id]
  have hc : MeasurePreserving (Subtype.val : PositiveFNDomain g n → FNCoordinateSpace g n)
      (positiveCoordinateMeasure g n) (volume.restrict (fnPositiveCone g n)) :=
    ⟨measurable_subtype_coe, positiveCoordinateMeasure_map g n⟩
  exact (single_slot_coordinate_volume _ i).comp (hc.comp hF)

end WP.V5.Local.BorderedWP
