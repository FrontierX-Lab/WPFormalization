import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobPatchCells

noncomputable section
namespace WP.V5.Brownian.BC.VertexRoot
open MeasureTheory Set
instance blackPort_fintype (p : PatchShape) : Fintype (BlackPort p) := Fintype.ofFinite _
set_option linter.style.nameCheck false in
instance instMeasurableSpaceBlackPort__out (p : PatchShape) : MeasurableSpace (BlackPort p) := ⊤
set_option linter.style.nameCheck false in
instance instMeasurableSingletonClassBlackPort__out (p : PatchShape) : MeasurableSingletonClass (BlackPort p) := ⟨fun _ => trivial⟩


end WP.V5.Brownian.BC.VertexRoot
