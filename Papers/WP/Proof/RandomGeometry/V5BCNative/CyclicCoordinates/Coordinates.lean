import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCoordinates.TurnBranch

/-! The global finite angle-array transformation is a literal recursor on
the actual shape, with a real measurable inverse and unit product Jacobian.
This does not assert preservation of the cut-blob/admissibility cells. -/
noncomputable section
open MeasureTheory
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def swingCoordinates : (s : Shape) → (a : Shape) →
    Coordinates s × Coordinates a ≃ᵐ Coordinates (swingLeft s a) :=
  BinaryTree.rec (fun a => (WP.V5.BC.splitHole a).symm)
    (fun _ l r L _ a => (turnBranch l r a).trans (L (.node () r a)))

theorem swingCoordinates_measurePreserving (s : Shape) :
    ∀ a : Shape, MeasurePreserving (swingCoordinates s a) := by
  induction s with
  | nil => intro a; exact (WP.V5.BC.measurePreserving_splitHole a).symm
  | node u l r hl hr =>
    cases u
    intro a
    exact (hl (.node () r a)).comp (turnBranch_measurePreserving l r a)

def successorCoordinates (s : Shape) : Coordinates s ≃ᵐ Coordinates (successorShape s) :=
  (WP.V5.BC.splitHole s).trans (MeasurableEquiv.prodComm.trans (swingCoordinates s .nil))

theorem successorCoordinates_measurePreserving (s : Shape) : MeasurePreserving (successorCoordinates s) := by
  exact (swingCoordinates_measurePreserving s .nil).comp
    (Measure.measurePreserving_swap.comp (WP.V5.BC.measurePreserving_splitHole s))

/-- The now-literal global angular root-seed map. Preservation of the actual
BlobPatchCell and root-type/gauge/graph interpretation remain proof work. -/
def successorRootBlob (d : RootBlobSeed) : RootBlobSeed :=
  ⟨successorPatch d.1,successorCoordinates d.1.shape d.2⟩

def successorRootBlobEquiv : RootBlobSeed ≃ RootBlobSeed :=
  Equiv.sigmaCongr successorPatchEquiv (fun p => (successorCoordinates p.shape).toEquiv)

theorem successorRootBlobEquiv_apply (d : RootBlobSeed) : successorRootBlobEquiv d = successorRootBlob d := rfl

theorem measurable_successorRootBlob : Measurable successorRootBlob := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  change Measurable (fun x : Coordinates p.shape =>
    (⟨successorPatch p,successorCoordinates p.shape x⟩ : RootBlobSeed))
  exact (WP.V5.BC.measurable_sigma_inclusion (successorPatch p)).comp
    (successorCoordinates p.shape).measurable

end WP.V5.Brownian.BC.CyclicReroot
