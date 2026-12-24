import Papers.WP.Proof.Local.GenuineCutModuli.ActualFixedWPFromOriginalSections
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceJointWPProbability

/-! The original fixed-length sections provide the same finite orbifold
WP measures and their normalized laws jointly on the actual total face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements

/-- On the true total unmarked moduli face, the finite WP and normalized
probability families come from exactly the original physical atlas on
each fixed external-length slice. -/
theorem exists_actual_reference_joint_WP_laws_of_length_sections
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g) (Z : Set (Fin n))
    (hSections : ∀ (K : Fin n → ℝ), (∀ j, 0 ≤ K j) → ∀ (E : ReferencePants R P g)
      (ell : PositiveInternalCuffLengths g n),
      ∃ (U : Set (PositiveInternalCuffLengths g n)), IsOpen U ∧ ell ∈ U ∧
        ∃ s : U → BorderedWP.MarkedClass P K, Continuous s ∧
          ∀ z : U, ∀ ρ : BorderedWP.MarkedRepresentation P K,
            BorderedWP.toMarkedClass ρ = s z →
              ∀ i, physicalLength (ρ.val.hom (E.axis i).deck) = z.val.val i) :
    let M := actualGeometricMarkingGroup P
    ∃ (F : ∀ L : LengthFace n Z, BorderedWP.ClassicalFNCoordinates D L.val)
      (ν : ∀ L : LengthFace n Z, Measure (BorderedWP.Moduli P L.val)),
      (∀ L, Nonempty (BorderedWP.OrbifoldMeasureCharts P (F L) M
        (BorderedWP.actualBorderedInversePrecompositionAction P L.val M) (ν L)) ∧
          0 < ν L univ ∧ ν L univ ≠ ⊤ ∧ IsProbabilityMeasure ((ν L univ)⁻¹ • ν L)) ∧
      Measurable (fun L => (ν L).map (moduliSlice P L)) ∧
      Measurable (fun L => (((ν L) univ)⁻¹ • ν L).map (moduliSlice P L)) ∧
      ∀ L, IsProbabilityMeasure ((((ν L) univ)⁻¹ • ν L).map (moduliSlice P L)) := by
  classical
  choose F ν hCharts using fun L : LengthFace n Z =>
    exists_actual_finite_fixed_WP_of_original_length_sections l D L.val L.nonnegative hSections
  exact ⟨F,ν,hCharts,actual_original_reference_joint_WP_probability l
    (actualGeometricMarkingGroup P) F ν (fun L => (hCharts L).1.some)
    (fun L => (hCharts L).2.2.1)⟩

end WP.V5.GenuineChildCut
