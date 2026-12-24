import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceCentredJointFN
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceJointWPMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOrbifoldProbability

/-! Normalizing literal original WP measures preserves measurability on
the actual total moduli face and gives probability on every fixed slice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource

/-- The actual normalized WP family is measurable on the original total
unmarked space and consists of the exact normalized fixed-slice laws. -/
theorem actual_original_reference_joint_WP_probability
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} {Z : Set (Fin n)}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (M : GeometricMarkingGroup P)
    (F : ∀ L : LengthFace n Z, BorderedWP.ClassicalFNCoordinates D L.val)
    (ν : ∀ L : LengthFace n Z, Measure (BorderedWP.Moduli P L.val))
    (O : ∀ L, BorderedWP.OrbifoldMeasureCharts P (F L) M
      (BorderedWP.actualBorderedInversePrecompositionAction P L.val M) (ν L))
    (hFinite : ∀ L, ν L univ ≠ ⊤) :
    Measurable (fun L => (ν L).map (moduliSlice P L)) ∧
      Measurable (fun L => (((ν L) univ)⁻¹ • ν L).map (moduliSlice P L)) ∧
      ∀ L, IsProbabilityMeasure ((((ν L) univ)⁻¹ • ν L).map (moduliSlice P L)) := by
  obtain ⟨C,chart,hChart,_⟩ := exists_actual_reference_centred_joint_FN_coordinates F l
  let A (L : LengthFace n Z) : BorderedWP.OrbifoldMeasureCharts P (C L) M
      (BorderedWP.actualBorderedInversePrecompositionAction P L.val M) (ν L) :=
    (O L).retargetSamePhysicalCuffs
  have hMeasure := actual_original_reference_joint_WP_measure_measurable M C ν A chart hChart
  refine ⟨hMeasure,?_,?_⟩
  · apply Measure.measurable_of_measurable_coe
    intro s hs
    have hMass (L : LengthFace n Z) : ((ν L).map (moduliSlice P L)) univ = ν L univ := by
      rw [Measure.map_apply (measurable_moduliSlice P L) MeasurableSet.univ,preimage_univ]
    have hEval (L : LengthFace n Z) :
        ((((ν L) univ)⁻¹ • ν L).map (moduliSlice P L)) s =
          (((ν L).map (moduliSlice P L)) univ)⁻¹ * ((ν L).map (moduliSlice P L)) s := by
      rw [Measure.map_smul _ (measurable_moduliSlice P L).aemeasurable,
        Measure.smul_apply,smul_eq_mul,hMass]
    simp_rw [hEval]
    exact (((Measure.measurable_coe MeasurableSet.univ).comp hMeasure).inv).mul
      ((Measure.measurable_coe hs).comp hMeasure)
  · intro L
    let : IsProbabilityMeasure (((ν L) univ)⁻¹ • ν L) :=
      BorderedWP.orbifoldMeasureCharts_normalized_probability (O L) (hFinite L)
    exact (Measure.isProbabilityMeasure_map_iff (measurable_moduliSlice P L).aemeasurable).mpr
      inferInstance

end WP.V5.Local.BorderedSource
