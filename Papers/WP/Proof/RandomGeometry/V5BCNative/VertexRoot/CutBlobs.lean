import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.Rerooting
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.CutDefinitions
import Mathlib.Logic.Relation

/-! BC §4.2 blobs as actual connected components after cutting the actual
nonobtuse Euclidean lambda edges. Original binary-tree vertices remain red;
red leaves are specifically the degree-one vertices. No arbitrary blob law. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.Geometry Common

/-- Complete actual vertex/corner/area mark, now retaining its actual root
blob component. No outside descendant is erased into a freely chosen decoder. -/
abbrev BlobRootChoice (c : Code) :=
  Σ b : Blob c, Σ v : BlobVertices c b, Corner c v.val × Triangle

def locateRootBlob (c : Code) (m : VertexCorner c) (z : Triangle) : BlobRootChoice c :=
  ⟨blobProjection c m.1, ⟨m.1,rfl⟩, (m.2,z)⟩

theorem locateRootBlob_vertex (c : Code) (m : VertexCorner c) (z : Triangle) :
    (locateRootBlob c m z).2.1.val = m.1 := rfl

theorem locateRootBlob_area_point (c : Code) (R : RegularGluing c)
    (m : VertexCorner c) (z : Triangle) :
    pieceMap c R.metric (locateRootBlob c m z).2.1.val
      (locateRootBlob c m z).2.2.2 = (areaRootedSpace c R m z).root := rfl

/-- The actual finite area-root's root-blob law, before simplifying its
fiber cardinality to BC's degree expression. This finite count reweighting
is PROVED from uniform vertex sampling, never a Source field. -/
theorem uniformVertex_rootBlob_law (c : Code) [Fintype (Vertex c)] :
    (vertexUniform c).map (blobProjection c) =
      (Nat.card (Vertex c) : ℝ≥0∞)⁻¹ •
        Measure.sum (fun b : Blob c =>
          (associatedVertexCount c b : ℝ≥0∞) • Measure.dirac b) := by
  rw [vertexUniform, Measure.map_smul _ (measurable_blobProjection c).aemeasurable,
    Measure.map_eq_sum _ _ (measurable_blobProjection c)]
  congr 1
  apply congrArg Measure.sum
  funext b
  congr 1
  rw [Measure.count_apply ((measurable_blobProjection c) (measurableSet_singleton b))]
  change (ENat.card (BlobVertices c b)).toENNReal = _
  rw [ENat.card_eq_coe_natCard]
  rfl

/-- Adding and then forgetting the independently uniform cyclic corner does
not alter the same actual root-blob bias. -/
theorem uniformVertexCorner_rootBlob_law (c : Code) [Fintype (Vertex c)] :
    (vertexCornerLaw c).map (fun m => blobProjection c m.1) =
      (vertexUniform c).map (blobProjection c) := by
  rw [show (fun m : VertexCorner c => blobProjection c m.1) =
    blobProjection c ∘ Sigma.fst by rfl,
    ← Measure.map_map (measurable_blobProjection c) (measurable_forgetCorner c),
    vertexCornerLaw_forget]

end WP.V5.Brownian.BC.VertexRoot
