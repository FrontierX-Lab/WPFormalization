import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestGeometry.AreaRoot

/-! Instantiation by the actual original Source/root/complete child dictionary.
There is NO Paired, gluing, metric, isometry or area result field to supply. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.RootForestGeometry
open Common VertexRoot P0RootProposal RootForestAddresses RootForestEdges RootForestLocalData
open WP.V5.Brownian.BC.Geometry

def sourcePatchVertex (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (i : InteriorIndex d.1) : Vertex (.inr w) := Classical.choose (hd.2.2.2.1 i)

lemma sourcePatchVertex_address (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (i : InteriorIndex d.1) : (sourcePatchVertex w d hd i).val=(patchInterior d i).val :=
  (Classical.choose_spec (hd.2.2.2.1 i)).1

/-- Literal recorded H² point, in the original source triangle with the
recorded patch address. This does not assert any probability law. -/
def sourceRecordedPoint (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (R : ChainMetricRegularity (.inr w)) : GluedSurface (.inr w) R :=
  pieceMap (.inr w) R (sourcePatchVertex w d hd m.1) m.2.2

/-- The full original and full graft chain surfaces are area-preserving
isometric with the SAME recorded root. All compatibility is proved below. -/
theorem actual_root_representation_isometry (w : Spine 0) (d : RootInfiniteSeed)
    (hd : RootRepresents w d) (m : PatchRootMark d.1) (R : RegularGluing (.inr w)) :
    ∃ G : GraftMetricRegularity (rootGraftedData d m),
    ∃ F : GluedSurface (.inr w) R.metric ≃ᵢ GraftedSurface (rootGraftedData d m) G,
      MeasurePreserving F (gluedArea (.inr w) R.metric) (graftedArea (rootGraftedData d m) G) ∧
      F (sourceRecordedPoint w d hd m R.metric)=graftedAreaRoot (rootGraftedData d m) G := by
  obtain ⟨e,hAddr,hData⟩ := actual_root_angles_lambdas_centres w d hd m
  let g := rootGraftedData d m
  have hLeaf (v : Vertex (.inr w)) : IsLeaf (.inr w) v ↔ graftLeaf g (e v) := by
    have h := (hData (e v)).1
    rw [e.symm_apply_apply] at h
    unfold IsLeaf
    rw [h]
    cases e v <;> rfl
  have hPair (v u : Vertex (.inr w)) (j k : Fin 3) :
      Paired (.inr w) v j u k ↔ graftPaired g (e v) j (e u) k := by
    simpa only [e.symm_apply_apply] using actual_root_paired_iff w d hd m e hAddr (e v) (e u) j k
  have hCentre (v : Vertex (.inr w)) (j : Fin 3) : graftCentre g (e v) j=vertexCentre (.inr w) v j := by
    have h := (hData (e v)).2.2 j
    rw [e.symm_apply_apply] at h
    cases he : e v <;> simpa only [graftCentre,g,he,Sum.elim_inl,Sum.elim_inr] using h.symm
  have hV : e (sourcePatchVertex w d hd m.1)=Sum.inl m.1 := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    apply Subtype.ext
    exact (sourcePatchVertex_address w d hd m.1).trans
      (actual_source_patch_address w d m e hAddr m.1).symm
  exact ⟨actualGraftRegularity (.inr w) g e hLeaf hPair hCentre R.metric,
    actualSurfaceIsometry (.inr w) g e hLeaf hPair hCentre R.metric,
    actualSurface_measurePreserving (.inr w) g e hLeaf hPair hCentre R,
    actualSurface_marked_point (.inr w) g e hLeaf hPair hCentre R.metric _ hV⟩

end WP.V5.Brownian.BC.RootForestGeometry
