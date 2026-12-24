import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCommonCuffTraceMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualBorderedMarkingAction

/-! The actual orbit action preserves the marked WP measure for the
mapping classes that preserve an original set of cuff traces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open MeasureTheory WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.Statements WP.V5.Local.BorderedSource

/-- An original lift preserving the original cuff collection has the exact
same measure action on the original bordered geometric marking quotient. -/
theorem actual_markedFNMeasure_invariant_under_cuff_trace_stabilizer
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)
    (M : GeometricMarkingGroup P) (l : SL2Lift (Deck R.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : M.geometricAut) (r : PeripheralRelabelling P (Equiv.refl (Fin n)))
    (ha : r.deck = a.val) (e : Equiv.Perm (Fin (pantsDimension g n)))
    (hTrace : ∀ j, (projection R.val ∘ r.lift) '' axisWall (D.axis j) = curveTrace (D.axis (e j))) :
    let B := BorderedWP.actualBorderedInversePrecompositionAction P L M
    MeasurePreserving (BorderedWP.move P L B (mappingClassOf P M a⁻¹))
      (BorderedWP.markedFNMeasure F) (BorderedWP.markedFNMeasure F) := by
  intro B
  have h := original_bordered_markedFNMeasure_preserved_of_common_cuff_traces l F F r e hTrace
  have he :
      BorderedWP.move P L B (mappingClassOf P M a⁻¹) = r.markedHomeomorph P L := by
    funext q
    obtain ⟨ρ,rfl⟩ := Quot.exists_rep q
    change B.action.smul (mappingClassOf P M a⁻¹) (BorderedWP.toMarkedClass ρ) = _
    rw [B.on_representatives]
    apply congrArg BorderedWP.toMarkedClass
    apply Subtype.ext
    change BorderedWP.precompose P L a⁻¹ ρ = r.precompose P ρ.val
    change (⟨ρ.val.hom.comp a.val.toMonoidHom⟩ : Representation R) =
      ⟨ρ.val.hom.comp r.deck.toMonoidHom⟩
    rw [ha]
  rwa [he]

end WP.V5.BoundaryRelabelProposal
