import Papers.WP.Proof.RandomGeometry.V5BCNative.CompletionOriginBarrier.PatchDistance
import Papers.WP.Proof.RandomGeometry.V5BCNative.Classical.FiniteCutMidpoint
import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginCactusConsumption.Relative
import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.RectifiableRoute

/-! Consume ONLY the approved finite prior inputs. The physical origin scale
and base height CANCEL IN A DIFFERENCE; neither is assumed to vanish. -/
noncomputable section
open Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.CompletionOriginBarrier
open Common VertexRoot P0RootProposal RootForestGeometry RootCutGeometry FiniteChainCompletion
open OriginCactusProposal OriginLevelDictionary CutMidpointProposal DecorationPath
open WP.V5.Brownian.BC.Geometry

def completionStrict (w : Spine 0) (h : ℕ) : StrictFiniteTree 0 :=
  ⟨completion w h,actual_completion_strict w h⟩

def finiteBasePoint (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (h : ℕ) (hH : observationDepth w d hd≤h) (j : BlackPort d.1) (R : FiniteRealization (completion w h)) :
    GluedSurface (.inl (completion w h)) R.geometry.regular.metric :=
  pieceMap (.inl (completion w h)) R.geometry.regular.metric (finitePortVertex w d hd h hH j)
    (triangleSide 0 (vertexCentre (.inl (completion w h)) (finitePortVertex w d hd h hH j) 0))

lemma actual_finite_base_level (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (h : ℕ) (hH : observationDepth w d hd≤h) (j : BlackPort d.1)
    (R : FiniteRealization (completion w h)) :
    finiteSignedOriginDistance (completion w h) R (finiteBasePoint w d hd h hH j R)=
      finitePhysicalEdgeLevel (completion w h) R (finitePortVertex w d hd h hH j) := by
  have hc := finitePortVertex_cut w d hd m h hH j
  have hc' : CutPair (.inl (completion w h)) (finitePortVertex w d hd h hH j) 0
      (finitePatchVertex w d hd h hH (portInterior d.1 (mark_associatedCount_pos d.1 m) j)) (portSide d.1 j) :=
    ⟨hc.1.symm,hc.2.2,hc.2.1⟩
  exact (Classical.published_finite_cut_midpoint (completionStrict w h) R _ _ 0 _ hc').trans
    (actual_incoming_side_level _ R _)

lemma actual_finite_physical_label_difference (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (v b : Vertex (.inl t.val)) :
    finitePhysicalEdgeLevel t.val R v-finitePhysicalEdgeLevel t.val R b=
      (incomingLabel (.inl t.val) v-incomingLabel (.inl t.val) b)/2 := by
  rw [actual_physical_edge_level t R v,actual_physical_edge_level t R b]
  ring

lemma actual_completion_level_gap (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (h : ℕ) (hH : observationDepth w d hd≤h) (j : BlackPort d.1)
    (R : FiniteRealization (completion w h)) (v : BoundedVertex (.inr w) h) :
    finitePhysicalEdgeLevel (completion w h) R (intoFinite w h v)-
      finiteSignedOriginDistance (completion w h) R (finiteBasePoint w d hd h hH j R)=
      (incomingLabel (.inr w) v.val-incomingLabel (.inr w) (sourcePortVertex w d hd j))/2 := by
  rw [actual_finite_base_level w d hd m h hH j R]
  have he : finitePhysicalEdgeLevel (completion w h) R (intoFinite w h v)-
      finitePhysicalEdgeLevel (completion w h) R (finitePortVertex w d hd h hH j)=
      (incomingLabel (.inl (completion w h)) (intoFinite w h v)-
        incomingLabel (.inl (completion w h)) (finitePortVertex w d hd h hH j))/2 :=
    actual_finite_physical_label_difference (completionStrict w h) R _ _
  have hb : incomingLabel (.inl (completion w h)) (finitePortVertex w d hd h hH j)=
      incomingLabel (.inr w) (sourcePortVertex w d hd j) :=
    (actual_intoFinite_data w h (portBounded w d hd h hH j)).2
  rw [he,(actual_intoFinite_data w h v).2,hb]

lemma actual_completion_root_height_lower (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (h : ℕ) (hH : observationDepth w d hd≤h) (j : BlackPort d.1)
    (R : FiniteRealization (completion w h)) :
    -cutLength ⟨d.1,(d.2.1,m,j)⟩≤
      finiteSignedOriginDistance (completion w h) R
        (pieceMap (.inl (completion w h)) R.geometry.regular.metric (finitePatchVertex w d hd h hH m.1) m.2.2)-
      finiteSignedOriginDistance (completion w h) R (finiteBasePoint w d hd h hH j R) := by
  exact OriginCactusConsumption.actual_relative_height_lower (completionStrict w h) R
    (finiteBasePoint w d hd h hH j R) _ (cutLength ⟨d.1,(d.2.1,m,j)⟩)
    (actual_finite_completion_decoration_distance w d hd h hH R.geometry.regular.metric m j)

/-- The finite physical separation argument uses a length bound with the
same actual root and cutpoint on this finite completion. -/
private theorem actual_finite_completion_barrier_of_length (w : Spine 0)
    (d : RootInfiniteSeed) (hd : RootRepresents w d) (m : PatchRootMark d.1)
    (h : ℕ) (hH : observationDepth w d hd≤h) (j : BlackPort d.1)
    (R : FiniteRealization (completion w h)) (L : ℝ)
    (hLength : dist
      (pieceMap (.inl (completion w h)) R.geometry.regular.metric (finitePatchVertex w d hd h hH m.1) m.2.2)
      (finiteBasePoint w d hd h hH j R) ≤ L)
    (v u : BoundedVertex (.inr w) h) (a : List Bool)
    (hv : v.val.val=some a)
    (hout : ¬∃ p : List Bool,(sourcePatchVertex w d hd m.1).val=some p ∧ a.IsPrefix p)
    (hin : ∃ p : List Bool,u.val.val=some p ∧ a.IsPrefix p) (z : Triangle) :
    max 0 (-L-(incomingLabel (.inr w) v.val-incomingLabel (.inr w) (sourcePortVertex w d hd j))/2)≤
      dist (pieceMap (.inl (completion w h)) R.geometry.regular.metric (finitePatchVertex w d hd h hH m.1) m.2.2)
        (pieceMap (.inl (completion w h)) R.geometry.regular.metric (intoFinite w h u) z) := by
  have ho : ¬∃ p : List Bool,(finitePatchVertex w d hd h hH m.1).val=some p ∧ a.IsPrefix p := hout
  have hi : ∃ p : List Bool,(intoFinite w h u).val=some p ∧ a.IsPrefix p := hin
  have hc := (Classical.published_finite_origin_cactus (completionStrict w h) R).2 a (intoFinite w h v) hv
    (finitePatchVertex w d hd h hH m.1) (intoFinite w h u) ho hi m.2.2 z
  have hg := actual_completion_level_gap w d hd m h hH j R v
  have hb := OriginCactusConsumption.actual_relative_height_lower (completionStrict w h) R
    (finiteBasePoint w d hd h hH j R) _ L hLength
  change -L ≤ finiteSignedOriginDistance (completion w h) R
      (pieceMap (.inl (completion w h)) R.geometry.regular.metric (finitePatchVertex w d hd h hH m.1) m.2.2) -
        finiteSignedOriginDistance (completion w h) R (finiteBasePoint w d hd h hH j R) at hb
  have hh : -L-
      (incomingLabel (.inr w) v.val-incomingLabel (.inr w) (sourcePortVertex w d hd j))/2≤
      finiteSignedOriginDistance (completion w h) R
        (pieceMap (.inl (completion w h)) R.geometry.regular.metric (finitePatchVertex w d hd h hH m.1) m.2.2)-
      finitePhysicalEdgeLevel (completion w h) R (intoFinite w h v) := by linarith
  exact (max_le_max le_rfl hh).trans ((le_add_of_nonneg_right (le_max_left 0 _)).trans hc)

/-- The actual finite cactus lower bound, with the actual physical scale
cancelled against the actual cut midpoint. No infinite result is an input. -/
theorem actual_finite_completion_barrier (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (h : ℕ) (hH : observationDepth w d hd≤h) (j : BlackPort d.1)
    (R : FiniteRealization (completion w h)) (v u : BoundedVertex (.inr w) h) (a : List Bool)
    (hv : v.val.val=some a)
    (hout : ¬∃ p : List Bool,(sourcePatchVertex w d hd m.1).val=some p ∧ a.IsPrefix p)
    (hin : ∃ p : List Bool,u.val.val=some p ∧ a.IsPrefix p) (z : Triangle) :
    max 0 (-cutLength ⟨d.1,(d.2.1,m,j)⟩-
      (incomingLabel (.inr w) v.val-incomingLabel (.inr w) (sourcePortVertex w d hd j))/2)≤
      dist (pieceMap (.inl (completion w h)) R.geometry.regular.metric (finitePatchVertex w d hd h hH m.1) m.2.2)
        (pieceMap (.inl (completion w h)) R.geometry.regular.metric (intoFinite w h u) z) := by
  apply actual_finite_completion_barrier_of_length w d hd m h hH j R _ ?_ v u a hv hout hin z
  exact actual_finite_completion_decoration_distance w d hd h hH R.geometry.regular.metric m j

/-- The original finite cactus bound with the exact Borel length of the
actual shared decoration route. -/
theorem actual_finite_completion_barrier_at_route_length (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (h : ℕ) (hH : observationDepth w d hd≤h) (j : BlackPort d.1)
    (R : FiniteRealization (completion w h)) (RInf : ChainMetricRegularity (.inr w))
    (v u : BoundedVertex (.inr w) h) (a : List Bool)
    (hv : v.val.val=some a)
    (hout : ¬∃ p : List Bool,(sourcePatchVertex w d hd m.1).val=some p ∧ a.IsPrefix p)
    (hin : ∃ p : List Bool,u.val.val=some p ∧ a.IsPrefix p) (z : Triangle) :
    max 0 (-decorationRouteLength ⟨d.1,(d.2.1,m,j)⟩-
      (incomingLabel (.inr w) v.val-incomingLabel (.inr w) (sourcePortVertex w d hd j))/2)≤
      dist (pieceMap (.inl (completion w h)) R.geometry.regular.metric (finitePatchVertex w d hd h hH m.1) m.2.2)
        (pieceMap (.inl (completion w h)) R.geometry.regular.metric (intoFinite w h u) z) := by
  obtain ⟨_,γ,_,_,hVar⟩ := actual_original_decoration_rectifiable_paths
    w d hd m j h hH RInf R.geometry.regular.metric
  have hDist := (eVariationOn.edist_le γ.extend (s := Icc (0:ℝ) 1)
    (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)).trans hVar
  rw [γ.extend_zero,γ.extend_one,edist_dist] at hDist
  have hL := (actual_decorationRouteLength_bounds d.1 d.2.1 m hd.2.1.2.2 j).1
  exact actual_finite_completion_barrier_of_length w d hd m h hH j R _
    ((ENNReal.ofReal_le_ofReal_iff hL).mp hDist) v u a hv hout hin z

end WP.V5.Brownian.BC.CompletionOriginBarrier
