import Papers.WP.Proof.RandomGeometry.V5BCNative.CompletionOriginBarrier.PatchRegion

/-! The SAME finite patch controls the root-to-cut distance in EVERY
sufficiently deep literal finite completion; no finite forest law is used. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace WP.V5.Brownian.BC.CompletionOriginBarrier
open Common VertexRoot P0RootProposal RootForestAddresses RootForestGeometry DecorationPath
open RootCutGeometry FiniteChainCompletion CyclicReroot
open WP.V5.Brownian.BC.Geometry

lemma original_midpoints_identified (c : Code) (R : ChainMetricRegularity c)
    (v u : Vertex c) (a b : Fin 3) (hp : Paired c v a u b) :
    pieceMap c R v (triangleSide a (vertexCentre c v a))=
      pieceMap c R u (triangleSide b (vertexCentre c u b)) := by
  apply projection_eq_of_glue c R
  rcases hp with hp | hp
  · exact Or.inl (glue_centres c v u a b hp)
  · exact Or.inr (glue_centres c u v b a hp)

section Patch
variable (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
  (h : ℕ) (hH : observationDepth w d hd≤h) (R : ChainMetricRegularity (.inl (completion w h)))

lemma finite_patch_midpoints_identified (i l : InteriorIndex d.1) (a b : Fin 3)
    (hp : indexedPaired d.1.shape (interiorEmbedding d.1 i) a (interiorEmbedding d.1 l) b) :
    pieceMap (.inl (completion w h)) R (finitePatchVertex w d hd h hH i) (sideMidpoint d.1 d.2.1 i a)=
      pieceMap (.inl (completion w h)) R (finitePatchVertex w d hd h hH l) (sideMidpoint d.1 d.2.1 l b) := by
  have hp' : Paired (P0RootProposal.patchCode d) (patchInterior d i) a (patchInterior d l) b :=
    (actual_Paired_indexed (⟨d.1.shape,d.2.1⟩ : FiniteTree) _ _ _ _).mpr hp
  have he (i : InteriorIndex d.1) (a : Fin 3) : sideMidpoint d.1 d.2.1 i a=
      triangleSide a (vertexCentre (.inl (completion w h)) (finitePatchVertex w d hd h hH i) a) := by
    rw [sideMidpoint,←actual_interior_centre,(finitePatchVertex_data w d hd h hH i).2.2 a]
    rfl
  rw [he i a,he l b]
  exact original_midpoints_identified _ R _ _ a b ((finitePatchVertex_paired w d hd h hH i l a b).mpr hp')

lemma finite_adjacent_reference_distance (i l : InteriorIndex d.1) (hp : InteriorPair d.1 i l) :
    dist (pieceMap (.inl (completion w h)) R (finitePatchVertex w d hd h hH i) (referencePoint d.1 d.2.1 i))
      (pieceMap (.inl (completion w h)) R (finitePatchVertex w d hd h hH l) (referencePoint d.1 d.2.1 l))≤2*legSum d.1 d.2.1 := by
  obtain ⟨a,b,hp⟩ := hp
  have he := finite_patch_midpoints_identified w d hd h hH R i l a b hp
  have hi := piece_dist_le (.inl (completion w h)) R (finitePatchVertex w d hd h hH i)
    (referencePoint d.1 d.2.1 i) (sideMidpoint d.1 d.2.1 i a)
  have hl := piece_dist_le (.inl (completion w h)) R (finitePatchVertex w d hd h hH l)
    (referencePoint d.1 d.2.1 l) (sideMidpoint d.1 d.2.1 l b)
  have ht := dist_triangle
    (pieceMap (.inl (completion w h)) R (finitePatchVertex w d hd h hH i) (referencePoint d.1 d.2.1 i))
    (pieceMap (.inl (completion w h)) R (finitePatchVertex w d hd h hH i) (sideMidpoint d.1 d.2.1 i a))
    (pieceMap (.inl (completion w h)) R (finitePatchVertex w d hd h hH l) (referencePoint d.1 d.2.1 l))
  rw [he,dist_comm (pieceMap _ R (finitePatchVertex w d hd h hH l) (sideMidpoint d.1 d.2.1 l b))] at ht
  rw [he] at hi
  linarith [leg_le_sum d.1 d.2.1 i a,leg_le_sum d.1 d.2.1 l b]

lemma finite_all_reference_distance (i l : InteriorIndex d.1) :
    dist (pieceMap (.inl (completion w h)) R (finitePatchVertex w d hd h hH i) (referencePoint d.1 d.2.1 i))
      (pieceMap (.inl (completion w h)) R (finitePatchVertex w d hd h hH l) (referencePoint d.1 d.2.1 l))≤
      (associatedCount d.1 : ℝ)*(2*legSum d.1 d.2.1) := by
  have hh := finite_reachable_distance_bound (interiorGraph d.1)
    (fun i => pieceMap (.inl (completion w h)) R (finitePatchVertex w d hd h hH i) (referencePoint d.1 d.2.1 i))
    (2*legSum d.1 d.2.1) (by positivity [legSum_nonneg d.1 d.2.1])
    (fun i l hi => finite_adjacent_reference_distance w d hd h hH R i l hi.2) i l
    (actual_interior_reachable d.1 d.2.1 hd.2.1.2.2 i l)
  simpa only [associatedCount,Nat.card_eq_fintype_card] using hh

/-- SAME root mark and SAME recorded cut midpoint, all h>=the proved finite
observation depth. Only normal regularity of the fixed finite metric enters. -/
theorem actual_finite_completion_decoration_distance (m : PatchRootMark d.1) (j : BlackPort d.1) :
    dist (pieceMap (.inl (completion w h)) R (finitePatchVertex w d hd h hH m.1) m.2.2)
      (pieceMap (.inl (completion w h)) R (finitePortVertex w d hd h hH j)
        (triangleSide 0 (vertexCentre (.inl (completion w h)) (finitePortVertex w d hd h hH j) 0)))≤
      cutLength ⟨d.1,(d.2.1,m,j)⟩ := by
  let hp := mark_associatedCount_pos d.1 m
  let i := portInterior d.1 hp j
  have hpair := (finitePortVertex_cut w d hd m h hH j).1
  have he := original_midpoints_identified (.inl (completion w h)) R _ _ (portSide d.1 j) 0 hpair
  have hcentre : triangleSide (portSide d.1 j)
      (vertexCentre (.inl (completion w h)) (finitePatchVertex w d hd h hH i) (portSide d.1 j))=
      portTrianglePoint d.1 d.2.1 hp j := by
    rw [(finitePatchVertex_data w d hd h hH i).2.2]
    rfl
  rw [hcentre] at he
  rw [←he]
  have h1 := piece_dist_le (.inl (completion w h)) R (finitePatchVertex w d hd h hH m.1)
    m.2.2 (referencePoint d.1 d.2.1 m.1)
  have h2 := finite_all_reference_distance w d hd h hH R m.1 i
  have h3 := piece_dist_le (.inl (completion w h)) R (finitePatchVertex w d hd h hH i)
    (referencePoint d.1 d.2.1 i) (portTrianglePoint d.1 d.2.1 hp j)
  have ht1 := dist_triangle
    (pieceMap (.inl (completion w h)) R (finitePatchVertex w d hd h hH m.1) m.2.2)
    (pieceMap (.inl (completion w h)) R (finitePatchVertex w d hd h hH m.1) (referencePoint d.1 d.2.1 m.1))
    (pieceMap (.inl (completion w h)) R (finitePatchVertex w d hd h hH i) (portTrianglePoint d.1 d.2.1 hp j))
  have ht2 := dist_triangle
    (pieceMap (.inl (completion w h)) R (finitePatchVertex w d hd h hH m.1) (referencePoint d.1 d.2.1 m.1))
    (pieceMap (.inl (completion w h)) R (finitePatchVertex w d hd h hH i) (referencePoint d.1 d.2.1 i))
    (pieceMap (.inl (completion w h)) R (finitePatchVertex w d hd h hH i) (portTrianglePoint d.1 d.2.1 hp j))
  change _≤dist m.2.2.val (referencePoint d.1 d.2.1 m.1).val+
    (associatedCount d.1 : ℝ)*(2*legSum d.1 d.2.1)+
    dist (referencePoint d.1 d.2.1 i).val (portTrianglePoint d.1 d.2.1 hp j).val
  linarith

end Patch
end WP.V5.Brownian.BC.CompletionOriginBarrier
