import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceLoopCuffReplacement
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedWPPantsMoveChain

/-! The actual full loop-cuff replacement is a genuine elementary move
for the original marked physical Weil–Petersson measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel FiniteCut.MarkedCut

/-- Choose the actual full reference replacement. For every boundary
length slice, its physical FN chart forms the original torus move with
the given old physical FN chart. -/
theorem exists_actual_reference_loop_cuff_measure_move
    (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {n g : ℕ} (P : PeripheralSystem R.val n) (D : ReferencePants R P g)
    (hf : OrbitSurface.area l.group univ ≠ ⊤) (e : Fin (pantsDimension g n))
    (hLoop : let C := actualReferencePantsCut R l P D
      let T := cutData l.group C.classes C.injective C.simple C.disjoint hf
        (peripheralCuspClassEquiv R.val l P)
      T.edgeVertex (e, 0) = T.edgeVertex (e, 1)) :
    ∃ E : ReferencePants R P g, (∀ j, j ≠ e → E.axis j = D.axis j) ∧
      ∀ {L : Fin n → ℝ} (C₀ : MeasurablePhysicalFNCoordinates D L)
        (C₁ : MeasurablePhysicalFNCoordinates E L),
        OriginalMarkedPantsMeasureMove (P := P) (g := g) (L := L) ⟨D, C₀⟩ ⟨E, C₁⟩ ∧
        C₀.measure = C₁.measure := by
  obtain ⟨E, hAxis, _, _, S, T, hS, hT⟩ :=
    exists_actual_reference_loop_cuff_replacement R l P D hf e hLoop
  refine ⟨E, hAxis, fun {_L} C₀ C₁ => ?_⟩
  have hTrace (j : {j // j ≠ e}) : curveTrace (D.axis j.val) = curveTrace (E.axis j.val) :=
    congrArg curveTrace (hAxis j.val j.property).symm
  exact ⟨OriginalMarkedPantsMeasureMove.torus e hTrace S T hS hT,
    original_measurable_ambient_signed_once_crossing_cuff_measure e l C₀ C₁ hTrace S T hS hT⟩

end WP.V5.BoundaryRelabelProposal
