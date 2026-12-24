import Papers.WP.Proof.RandomGeometry.V5BCNative.RootCutGeometry.SelectedCut

/-! The original and its actual orbit quotient obey the SAME finite
recorded-decoration length bound. The selected cut point is literal;
no shortest path being decoration-determined is asserted. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootCutGeometry
open Common VertexRoot P0RootProposal RootForestAddresses RootForestEdges RootForestGeometry DecorationPath
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

def sourcePortVertex (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (j : BlackPort d.1) : Vertex (.inr w) := Classical.choose (hd.2.2.2.2.1 j)

lemma sourcePortVertex_address (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (j : BlackPort d.1) : (sourcePortVertex w d hd j).val=(patchStub d j).val :=
  (Classical.choose_spec (hd.2.2.2.2.1 j)).1

def sourcePortPoint (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (j : BlackPort d.1) (R : ChainMetricRegularity (.inr w)) : GluedSurface (.inr w) R :=
  pieceMap (.inr w) R (sourcePortVertex w d hd j)
    (triangleSide 0 (vertexCentre (.inr w) (sourcePortVertex w d hd j) 0))

theorem actual_original_decoration_distance (w : Spine 0) (d : RootInfiniteSeed)
    (hd : RootRepresents w d) (m : PatchRootMark d.1) (j : BlackPort d.1)
    (R : ChainMetricRegularity (.inr w)) :
    dist (sourceRecordedPoint w d hd m R) (sourcePortPoint w d hd j R)≤
      cutLength ⟨d.1,(d.2.1,m,j)⟩ := by
  obtain ⟨e,hAddr,hLeaf,hPair,hCentre,hV⟩ := actual_complete_root_diagram w d hd m
  let g := rootGraftedData d m
  let G := actualGraftRegularity (.inr w) g e hLeaf hPair hCentre R
  let F := actualSurfaceIsometry (.inr w) g e hLeaf hPair hCentre R
  have hroot : F (sourceRecordedPoint w d hd m R)=graftedAreaRoot g G :=
    actualSurface_marked_point (.inr w) g e hLeaf hPair hCentre R _ hV
  have hBase : e (sourcePortVertex w d hd j)=Sum.inr ⟨j,firstChildVertex g j⟩ := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    apply Subtype.ext
    exact (sourcePortVertex_address w d hd j).trans
      (actual_source_first_address w d hd m e hAddr j).symm
  have hport : F (sourcePortPoint w d hd j R)=graftProjection g G (portChildPoint g j) := by
    unfold sourcePortPoint
    rw [actualSurface_piece,hBase,←hCentre (sourcePortVertex w d hd j) 0,hBase]
    rfl
  calc
    dist (sourceRecordedPoint w d hd m R) (sourcePortPoint w d hd j R)=
        dist (F (sourceRecordedPoint w d hd m R)) (F (sourcePortPoint w d hd j R)) :=
      (F.isometry.dist_eq _ _).symm
    _ =dist (graftedAreaRoot g G) (graftProjection g G (portChildPoint g j)) := by rw [hroot,hport]
    _ ≤cutLength ⟨d.1,(d.2.1,m,j)⟩ := actual_cell_decoration_distance_bound g G hd.2.1 j

/-- SAME actual Gamma, original quotient metric and original developing
charts. No area/Palm law, Borel selection or physical-origin offset enters. -/
theorem actual_orbit_decoration_distance (w : Spine 0) (d : RootInfiniteSeed)
    (hd : RootRepresents w d) (m : PatchRootMark d.1) (j : BlackPort d.1)
    (R : DevelopingRealization (.inr w)) :
    let := metricSpaceFromSpecification (actualGroup R.atlas R.holonomy) R.orbitGeometry
    dist (projection (actualGroup R.atlas R.holonomy)
      (R.atlas.chart (sourcePatchVertex w d hd m.1) • m.2.2.val))
      (projection (actualGroup R.atlas R.holonomy)
        (R.atlas.chart (sourcePortVertex w d hd j) •
          (triangleSide 0 (vertexCentre (.inr w) (sourcePortVertex w d hd j) 0)).val))≤
      cutLength ⟨d.1,(d.2.1,m,j)⟩ := by
  let := metricSpaceFromSpecification (actualGroup R.atlas R.holonomy) R.orbitGeometry
  have h := (R.isometry.isometry.dist_eq (sourceRecordedPoint w d hd m R.regular.metric)
    (sourcePortPoint w d hd j R.regular.metric)).trans_le
      (actual_original_decoration_distance w d hd m j R.regular.metric)
  simpa only [sourceRecordedPoint,sourcePortPoint,R.onPieces] using h

end WP.V5.Brownian.BC.RootCutGeometry
