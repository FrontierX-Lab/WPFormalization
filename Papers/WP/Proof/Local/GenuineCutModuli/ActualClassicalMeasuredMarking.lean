import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferenceWPProbabilityFamily
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedParentCoordinates
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SignedCommonCuffMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSliceCoordinates

/-! Choose the actual topological FN chart on the adapted reference pants,
without changing the original marked measure. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.GenuineChildCut

open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.BoundaryRelabelProposal
open scoped UpperHalfPlane MatrixGroups

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {E : ReferencePants R P g} {L : Fin n → ℝ}

/-- The charts on the same oriented axes have the same direct measure. -/
theorem measurable_cuff_measure_eq (C₀ C₁ : MeasurablePhysicalFNCoordinates E L) :
    C₀.measure = C₁.measure := by
  let H := C₀.chart.symm.trans C₁.chart
  have rep (p : PositiveFNDomain g n) : ∃ ρ : BorderedWP.MarkedRepresentation P L,
      C₀.chart (BorderedWP.toMarkedClass ρ) = p := by
    obtain ⟨ρ,h⟩ := Quot.exists_rep (C₀.chart.symm p)
    exact ⟨ρ,(congrArg C₀.chart h).trans (C₀.chart.apply_symm_apply p)⟩
  have hH : MeasurePreserving H (positiveCoordinateMeasure g n)
      (positiveCoordinateMeasure g n) := by
    refine positiveCoordinateMeasure_preserved_of_signed_measurable_cuffs H
      (Equiv.refl _) (fun _ => 1) (fun _ => Or.inl rfl) ?_ ?_
    · intro p
      obtain ⟨ρ,rfl⟩ := rep p
      funext i
      change (C₁.chart (C₀.chart.symm (C₀.chart _))).val.1 i =
        (C₀.chart (BorderedWP.toMarkedClass ρ)).val.1 i
      rw [C₀.chart.symm_apply_apply,C₀.actualLength,C₁.actualLength]
    · intro p i t
      obtain ⟨ρ,rfl⟩ := rep p
      obtain ⟨τ,hτ⟩ := C₀.physicalTwists ρ i t
      change H (borderedFNTwistCoordinate i _ t) = borderedFNTwistCoordinate i (H _) (1*t)
      rw [one_mul,←C₀.actualTwist ρ τ i t hτ]
      simp only [H,MeasurableEquiv.trans_apply,MeasurableEquiv.symm_apply_apply,
        C₁.actualTwist ρ τ i t hτ]
  have hComp : (C₁.chart.symm : PositiveFNDomain g n → _) ∘ H = C₀.chart.symm :=
    funext fun p => C₁.chart.symm_apply_apply (C₀.chart.symm p)
  rw [MeasurablePhysicalFNCoordinates.measure,MeasurablePhysicalFNCoordinates.measure,
    ←hComp,←Measure.map_map C₁.chart.symm.measurable H.measurable,hH.map_eq]

/-- Supply the homeomorphism required by the original physical readout. -/
theorem exists_classical_same_marked_measure (C₀ : MeasurablePhysicalFNCoordinates E (fun _ => 0))
    (Z : BorderedWP.ZeroSliceIdentification P) :
    ∃ (F : FN.ClassicalFNCoordinates E) (C : MeasurablePhysicalFNCoordinates E (fun _ => 0)),
      C.measure = C₀.measure ∧ ∀ p, originalAdaptedParentCoordinates E C Z p = F.chart p := by
  obtain ⟨F,_,_⟩ := exists_actual_reference_cofinite_WP_law E
  let C := MeasurablePhysicalFNCoordinates.ofClassical (BorderedWP.actualZeroSliceCoordinates F)
  refine ⟨F,C,measurable_cuff_measure_eq C C₀,?_⟩
  have hZ (p : BorderedWP.MarkedClass P (fun _ => 0)) :
      (BorderedWP.actualZeroSliceIdentification P).marked p = Z.marked p := by
    obtain ⟨ρ,rfl⟩ := Quot.exists_rep p
    exact ((BorderedWP.actualZeroSliceIdentification P).marked_rep ρ).trans (Z.marked_rep ρ).symm
  intro p
  change F.chart ((BorderedWP.actualZeroSliceIdentification P).marked (Z.marked.symm p)) = F.chart p
  rw [hZ,Z.marked.apply_symm_apply]

end WP.V5.GenuineChildCut
