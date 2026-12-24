import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceFourCuspPartition
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ReferenceOneCuffSeparating
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeCuffLabelPermutation
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeSeparatingCuffMeasure

/-! The original four-ended reference charts have a common marked
measure after basing the correct outer-label ordering at their waist. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.Local.BorderedSource WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicModel.CompleteFiniteType

/-- The same relative marking identifies the actual sole waist and the
original marked WP measure of both complete four-ended reference
charts, uniformly in every prescribed mixed external length tuple. -/
theorem original_four_cusp_same_waist_marked_measure
    {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 4)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hCap : ClosedPlanarBoundaryCapping) (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (hg : geometricGenus l.group hf = 0)
    (K : {p : FilledPoint l.group // p ≠
      newPoint l.group (peripheralCuspClassEquiv R.val l P (Fin.last 3))} ≃ₜ ℂ)
    (D E : ReferencePants R P 0) (i : Fin (pantsDimension 0 4)) :
    ∃ (σ : Equiv.Perm (Fin 4)) (r : PeripheralRelabelling P σ) (s : ℤ),
      σ (Fin.last 3) = Fin.last 3 ∧ (s = 1 ∨ s = -1) ∧
      r.deck (E.axis i).deck = (D.axis i).deck ^ s ∧
      ∀ (L : Fin 4 → ℝ) (C₀ : BorderedWP.ClassicalFNCoordinates D L)
        (C₁ : BorderedWP.ClassicalFNCoordinates E (L ∘ σ)),
      MeasurePreserving (r.markedHomeomorph P L)
        (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) := by
  obtain ⟨A,hA⟩ := original_four_cusp_axis_disk_end_count l P K hCap hf hg (E.axis i) (E.simple i)
  obtain ⟨B,hB⟩ := original_four_cusp_axis_disk_end_count l P K hCap hf hg (D.axis i) (D.simple i)
  obtain ⟨σ,r,s,hRoot,hs,hAxis,hSides⟩ := original_normalized_cuff_relabelling_of_equal_bounded_end_count
    P l K (E.axis i) (D.axis i) (E.sides i) (D.sides i) (D.simple i) A B (hA.trans hB.symm)
  refine ⟨σ,r,s,hRoot,hs,hAxis,fun L C₀ C₁ => ?_⟩
  have hOne : Subsingleton (Fin (pantsDimension 0 4)) := by
    change Subsingleton (Fin 1)
    infer_instance
  have hD := original_four_cusp_reference_separating_presentation D i
  have hE := original_four_cusp_reference_separating_presentation E i
  rcases hSides with h | h
  · refine original_bordered_relative_single_separating_cuff_measure C₀ C₁ r i
      hOne hD hE s hs hAxis false ?_ ?_
    · intro d hd
      exact h.1 ▸ Subgroup.mem_map_of_mem r.deck.toMonoidHom hd
    · intro d hd
      exact h.2 ▸ Subgroup.mem_map_of_mem r.deck.toMonoidHom hd
  · refine original_bordered_relative_single_separating_cuff_measure C₀ C₁ r i
      hOne hD hE s hs hAxis true ?_ ?_
    · intro d hd
      exact h.1 ▸ Subgroup.mem_map_of_mem r.deck.toMonoidHom hd
    · intro d hd
      exact h.2 ▸ Subgroup.mem_map_of_mem r.deck.toMonoidHom hd

#print axioms original_four_cusp_same_waist_marked_measure

end WP.V5.BoundaryRelabelProposal
