import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestGeometry.Metric

/-! Unnormalized area is transported by reindexing the SAME ideal triangles.
The marked point remains its literal triangle coordinate. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.RootForestGeometry
open Common VertexRoot RootForestEdges
open WP.V5.Brownian.BC.Geometry CyclicReroot

section Diagram
variable (c : Code) (g : GraftedData) (e : Vertex c ≃ GraftVertex g)
  (hLeaf : ∀ v,IsLeaf c v ↔ graftLeaf g (e v))
  (hPair : ∀ v w j k,Paired c v j w k ↔ graftPaired g (e v) j (e w) k)
  (hCentre : ∀ v j,graftCentre g (e v) j=vertexCentre c v j)
include hLeaf hPair hCentre

lemma actualSurface_piece (R : ChainMetricRegularity c) (v : Vertex c) (z : Triangle) :
    actualSurfaceIsometry c g e hLeaf hPair hCentre R (pieceMap c R v z)=
      graftPiece g (actualGraftRegularity c g e hLeaf hPair hCentre R) (e v) z :=
  actualSurface_projection c g e hLeaf hPair hCentre R (v,z)

lemma actualTargetPiece_continuous (R : RegularGluing c) (v : GraftVertex g) :
    Continuous (graftPiece g (actualGraftRegularity c g e hLeaf hPair hCentre R.metric) v) := by
  let F := actualSurfaceIsometry c g e hLeaf hPair hCentre R.metric
  have he : F ∘ pieceMap c R.metric (e.symm v)=
      graftPiece g (actualGraftRegularity c g e hLeaf hPair hCentre R.metric) v := by
    funext z
    rw [Function.comp_apply,actualSurface_piece,e.apply_symm_apply]
  exact he ▸ F.isometry.continuous.comp (R.pieces_continuous _)

lemma actualSurface_piece_area (R : RegularGluing c) (v : Vertex c) :
    (triangleArea.map (pieceMap c R.metric v)).map
      (actualSurfaceIsometry c g e hLeaf hPair hCentre R.metric)=
      triangleArea.map (graftPiece g (actualGraftRegularity c g e hLeaf hPair hCentre R.metric) (e v)) := by
  rw [Measure.map_map (actualSurfaceIsometry c g e hLeaf hPair hCentre R.metric).isometry.continuous.measurable
    (R.pieces_continuous v).measurable]
  exact congrArg (fun f => triangleArea.map f)
    (funext (actualSurface_piece c g e hLeaf hPair hCentre R.metric v))

lemma actualSurface_area (R : RegularGluing c) :
    (gluedArea c R.metric).map (actualSurfaceIsometry c g e hLeaf hPair hCentre R.metric)=
      graftedArea g (actualGraftRegularity c g e hLeaf hPair hCentre R.metric) := by
  rw [gluedArea,Measure.map_sum
    (actualSurfaceIsometry c g e hLeaf hPair hCentre R.metric).isometry.continuous.measurable.aemeasurable]
  simp_rw [actualSurface_piece_area c g e hLeaf hPair hCentre R]
  exact Measure.sum_comp_equiv e (fun v => triangleArea.map
    (graftPiece g (actualGraftRegularity c g e hLeaf hPair hCentre R.metric) v))

lemma actualSurface_measurePreserving (R : RegularGluing c) :
    MeasurePreserving (actualSurfaceIsometry c g e hLeaf hPair hCentre R.metric)
      (gluedArea c R.metric) (graftedArea g (actualGraftRegularity c g e hLeaf hPair hCentre R.metric)) :=
  ⟨(actualSurfaceIsometry c g e hLeaf hPair hCentre R.metric).isometry.continuous.measurable,
    actualSurface_area c g e hLeaf hPair hCentre R⟩

lemma actualSurface_marked_point (R : ChainMetricRegularity c) (v : Vertex c)
    (hV : e v=Sum.inl g.mark.1) :
    actualSurfaceIsometry c g e hLeaf hPair hCentre R (pieceMap c R v g.mark.2.2)=
      graftedAreaRoot g (actualGraftRegularity c g e hLeaf hPair hCentre R) := by
  rw [actualSurface_piece,hV]
  rfl

end Diagram
end WP.V5.Brownian.BC.RootForestGeometry
