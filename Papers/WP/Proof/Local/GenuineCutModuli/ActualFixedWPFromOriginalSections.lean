import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFixedFNFromRawTwists
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceRawPhysicalTwists
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPartialCutHigherIntersection
import Papers.WP.Proof.Local.DisjointCarriers.ActualStableReferencePants
import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferenceFixedWPOrbifold

/-! Original fixed-slice WP measure from actual local length sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BasedCarrier WP.V5.Local.Statements
open WP.V5.BoundaryRelabelProposal WP.V5.Stage1.DisjointCarriers

/-- Original fixed-L length sections produce a finite positive WP orbifold
measure and a probability measure on the same original unmarked space. -/
theorem exists_actual_finite_fixed_WP_of_original_length_sections
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g) (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j)
    (hSections : ∀ (K : Fin n → ℝ), (∀ j, 0 ≤ K j) → ∀ (E : ReferencePants R P g)
      (ell : PositiveInternalCuffLengths g n),
      ∃ (U : Set (PositiveInternalCuffLengths g n)), IsOpen U ∧ ell ∈ U ∧
        ∃ s : U → BorderedWP.MarkedClass P K, Continuous s ∧
          ∀ z : U, ∀ ρ : BorderedWP.MarkedRepresentation P K,
            BorderedWP.toMarkedClass ρ = s z →
              ∀ i, physicalLength (ρ.val.hom (E.axis i).deck) = z.val.val i) :
    ∃ (F : BorderedWP.ClassicalFNCoordinates D L) (ν : Measure (BorderedWP.Moduli P L)),
      Nonempty (BorderedWP.OrbifoldMeasureCharts P F (actualGeometricMarkingGroup P)
        (BorderedWP.actualBorderedInversePrecompositionAction P L (actualGeometricMarkingGroup P))
        ν) ∧ 0 < ν univ ∧ ν univ ≠ ⊤ ∧ IsProbabilityMeasure ((ν univ)⁻¹ • ν) := by
  classical
  obtain ⟨R₃,P₃,D₃,_⟩ := exists_actual_reference_pants_with_cuff_lengths 0 3 (by decide)
    ⟨fun _ => 1,fun _ => zero_lt_one⟩ (fun _ => 0)
  have hChart (K : Fin n → ℝ) (hK : ∀ j, 0 ≤ K j) (E : ReferencePants R P g) :
      Nonempty (BorderedWP.ClassicalFNCoordinates E K) :=
    exists_actual_fixed_FN_coordinates_of_raw_twists_and_length_sections l E R₃ P₃ D₃ K hK
      (actual_reference_mixed_slice_retains_raw_physical_twist E) (hSections K hK E)
  let F := (hChart L hL D).some
  have hZero : ∀ _ : Fin n, 0 ≤ (0 : ℝ) := fun _ => le_rfl
  let C₀ (E : ReferencePants R P g) :=
    MeasurablePhysicalFNCoordinates.ofClassical (hChart (fun _ => 0) hZero E).some
  let C (E : ReferencePants R P g) :=
    MeasurablePhysicalFNCoordinates.ofClassical (hChart L hL E).some
  obtain ⟨ν,hν⟩ := exists_actual_finite_fixed_reference_WP l hL F
    (actualGeometricMarkingGroup P) C₀ C (actual_geometric_reference_pants_paths l D)
  exact ⟨F,ν,hν⟩

end WP.V5.GenuineChildCut
