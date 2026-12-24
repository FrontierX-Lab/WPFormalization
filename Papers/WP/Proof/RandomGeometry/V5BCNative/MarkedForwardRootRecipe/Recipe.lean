import Papers.WP.Proof.RandomGeometry.V5BCNative.RedSlotDisintegration.AnySide
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.RootMarks

/-! The full forward root recipe keeps the actual patch coordinates, a
uniform associated red-tree vertex, a uniform corner of that vertex and an
independent area point in the fixed ideal triangle.  This is a measure
identity, not an identification with the original finite marked tree. -/
noncomputable section
namespace WP.V5.Brownian.BC.MarkedForwardRootRecipe
open Common VertexRoot RedSlotDisintegration MeasureTheory Set
open scoped ENNReal

/-- Literal no-red plus incoming-red/angular-slot recipe followed by the
SAME original vertex/corner/area-mark kernel. -/
def forwardRootDecorationQ : Measure RootDecoration :=
  forwardAnySideQ.bind attachRootMark

theorem actual_forward_rootDecorationQ : forwardRootDecorationQ = rootDecorationQ := by
  rw [forwardRootDecorationQ, actual_forward_rootPatchQ, rootDecorationQ]

/-- Read the angular seed stored in the complete genuine root decoration. -/
def recordedAngular (d : RootDecoration) : RootBlobSeed := ⟨d.1,d.2.1⟩

theorem measurable_recordedAngular : Measurable recordedAngular := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  exact (WP.V5.BC.measurable_sigma_inclusion p).comp measurable_fst

/-- Joint angular/mark law with the angular seed recorded literally. -/
def forwardRecordedRootQ : Measure (RootBlobSeed × RootDecoration) :=
  forwardRootDecorationQ.map (fun d => (recordedAngular d,d))

/-- Joint native law retains exactly the same root coordinates and mark. -/
def nativeRecordedRootQ : Measure (RootBlobSeed × RootDecoration) :=
  rootDecorationQ.map (fun d => (recordedAngular d,d))

theorem actual_forward_recordedRootQ : forwardRecordedRootQ = nativeRecordedRootQ := by
  rw [forwardRecordedRootQ, actual_forward_rootDecorationQ, nativeRecordedRootQ]

end WP.V5.Brownian.BC.MarkedForwardRootRecipe
