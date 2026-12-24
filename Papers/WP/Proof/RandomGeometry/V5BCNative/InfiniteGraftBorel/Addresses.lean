import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteGraftBorel.Fibre
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarAddressCompletion.Address

/-! Exact original finite patch addresses; all depend only on a fixed
shape/index and never on its continuous angle coordinates. -/
noncomputable section
namespace WP.V5.Brownian.BC.InfiniteGraftBorel
open MeasureTheory Common VertexRoot CyclicReroot CodeCoordinates StarAddressCompletion
open WP.V5.Brownian.BC.Geometry

def indexAddress (s : Shape) (i : VertexIndex s) : Option (List Bool) :=
  Sum.elim (fun _ => none) (fun j => some (nodeAddress s j)) i

def interiorAddress (p : PatchShape) (i : InteriorIndex p) : Option (List Bool) :=
  indexAddress p.shape (interiorEmbedding p i)

def stubAddress (p : PatchShape) (j : BlackPort p) : Option (List Bool) :=
  indexAddress p.shape (vertexPartitionEquiv p.shape (Sum.inr j.val))

theorem vertexIndex_address (t : FiniteTree) (i : VertexIndex t.1) :
    (vertexIndexEquiv t i).val=indexAddress t.1 i := by
  change (vertexIndexToAddress t i).val=_
  cases i <;> rfl

theorem patchVertex_address (g : GraftedData) (i : InteriorIndex g.patch) :
    (patchVertex g i).val=interiorAddress g.patch i :=
  vertexIndex_address ⟨g.patch.shape,g.angles⟩ (interiorEmbedding g.patch i)

theorem blackStub_address (g : GraftedData) (j : BlackPort g.patch) :
    (blackStub g j).val=stubAddress g.patch j :=
  vertexIndex_address ⟨g.patch.shape,g.angles⟩ (vertexPartitionEquiv g.patch.shape (Sum.inr j.val))

@[fun_prop] theorem measurable_interiorAddress (p : PatchShape) : Measurable (interiorAddress p) :=
  measurable_of_countable _

@[fun_prop] theorem measurable_stubAddress (p : PatchShape) : Measurable (stubAddress p) :=
  measurable_of_countable _

end WP.V5.Brownian.BC.InfiniteGraftBorel
