import Papers.WP.Proof.RandomGeometry.V5BCNative.PairedSideHeight.Neighbours

/-! WHOLE actual finite child-side loops, for the same original finite
representation, marked point and positive gauge. No descendant-separation,
infinite realization, area/Palm or desired limit is assumed or asserted. -/
noncomputable section
namespace WP.V5.Brownian.BC.PairedSideHeight
open Common VertexRoot FiniteAnySidePriorProposal FiniteUniformRootMark
open FiniteForestGeometry FiniteForestOriginLevels FiniteForestCuts
open CutMidpointProposal OriginCactusProposal DecorationPath
open WP.V5.Brownian.BC.Geometry CyclicReroot

lemma original_child_side_partner (q : MarkedCode) (d : FiniteForestSeed)
    (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
    (r : Vertex (.inl (forgetMark q)) → Fin 3)
    (hPair : ∀ v w j k,Paired (.inl (forgetMark q)) v j w k ↔
      forestPaired d (e v) (turnSide (r v) j) (e w) (turnSide (r w) k))
    (p : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 p))) :
    ∃ (b : Vertex (.inl (forgetMark q))) (k : Fin 3),Paired (.inl (forgetMark q))
      (originalChildVertex q d e p v) (originalChildSide q d e r p v) b k := by
  obtain ⟨u,k,hp⟩ := actual_forest_incoming_partner d p v
  let b := e.symm u
  let j := (portRotation (r b)).symm k
  have hb : e b=u := e.apply_symm_apply _
  have hj : turnSide (r b) j=k := by rw [←portRotation_apply];exact (portRotation (r b)).apply_symm_apply _
  have he : e (originalChildVertex q d e p v)=Sum.inr ⟨p,v⟩ := e.apply_symm_apply _
  refine ⟨b,j,(hPair _ _ _ _).mpr ?_⟩
  erw [he,actual_child_side_rotation,hb,hj]
  exact hp

section Diagram
variable (q : MarkedCode) (d : FiniteForestSeed)
  (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
  (r : Vertex (.inl (forgetMark q)) → Fin 3) (s : ℝ) (hs : 0<s)
  (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
  (hLeaf : ∀ v,IsLeaf (.inl (forgetMark q)) v ↔ forestLeaf d (e v))
  (hPair : ∀ v w j k,Paired (.inl (forgetMark q)) v j w k ↔
    forestPaired d (e v) (turnSide (r v) j) (e w) (turnSide (r w) k))
  (hL : ∀ v j,forestLambda d (e v) (turnSide (r v) j)=s*vertexLambdas (.inl (forgetMark q)) v j)
  (R : FiniteRealization (forgetMark q))
include s hs hq hLeaf hPair hL

theorem actual_original_child_loop_barrier_at_route_length (hd : BlobPatchCell d.1 d.2.1.1)
    (hc : ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2)
    (hV : e (finiteMarkedVertex q)=Sum.inl d.2.1.2.1)
    (hPoint : triangleCycle^[(r (finiteMarkedVertex q)).val] q.2.2.2.2=d.2.1.2.2.2)
    (p : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 p))) (z : ℝ) :
    max 0 (-decorationRouteLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-incomingLabel (.inl (d.2.2 p)) v.val/2)≤
      dist (markedPoint q R) (pieceMap (.inl (forgetMark q)) R.geometry.regular.metric
        (originalChildVertex q d e p v) (triangleSide (originalChildSide q d e r p v) z)) := by
  obtain ⟨b,k,hp⟩ := original_child_side_partner q d e r hPair p v
  have hside := actual_paired_side_height ⟨forgetMark q,hq⟩ R _ _ _ _ hp z
  have hgap := actual_root_height_gap_at_route_length q d e r s hs hq hLeaf hPair hL R hd hc hV hPoint p v
  have hLip := (Classical.published_finite_origin_cactus ⟨forgetMark q,hq⟩ R).1
  have hdist := hLip.dist_le_mul (markedPoint q R)
    (pieceMap (.inl (forgetMark q)) R.geometry.regular.metric
      (originalChildVertex q d e p v) (triangleSide (originalChildSide q d e r p v) z))
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hdist
  refine max_le dist_nonneg ?_
  have hh := le_abs_self (finiteSignedOriginDistance (forgetMark q) R (markedPoint q R)-
    finiteSignedOriginDistance (forgetMark q) R (pieceMap (.inl (forgetMark q)) R.geometry.regular.metric
      (originalChildVertex q d e p v) (triangleSide (originalChildSide q d e r p v) z)))
  linarith

theorem actual_original_child_loop_barrier (hd : BlobPatchCell d.1 d.2.1.1)
    (hc : ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2)
    (hV : e (finiteMarkedVertex q)=Sum.inl d.2.1.2.1)
    (hPoint : triangleCycle^[(r (finiteMarkedVertex q)).val] q.2.2.2.2=d.2.1.2.2.2)
    (p : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 p))) (z : ℝ) :
    max 0 (-cutLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-incomingLabel (.inl (d.2.2 p)) v.val/2)≤
      dist (markedPoint q R) (pieceMap (.inl (forgetMark q)) R.geometry.regular.metric
        (originalChildVertex q d e p v) (triangleSide (originalChildSide q d e r p v) z)) := by
  have hLength := (actual_decorationRouteLength_bounds d.1 d.2.1.1 d.2.1.2 hd.2.2 p).2
  exact (max_le_max le_rfl (by linarith only [hLength])).trans
    (actual_original_child_loop_barrier_at_route_length q d e r s hs hq hLeaf hPair hL
      R hd hc hV hPoint p v z)

end Diagram

/-- Actual finite full-graft ENTIRE-loop barrier, from its original complete
representation and true pi/2 children. The target metric is DERIVED from the
same original quotient, not a supplied arbitrary metric or new result field. -/
theorem actual_finite_representation_child_loop_barrier_at_route_length (q : MarkedCode) (d : FiniteForestSeed)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hrep : FiniteMarkedForestRepresents q d)
    (hc : ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2)
    (R : FiniteRealization (forgetMark q)) :
    ∃ G : GraftMetricRegularity (finiteGraftedData d),
      ∀ (p : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 p))) (z : ℝ),
        max 0 (-decorationRouteLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-incomingLabel (.inl (d.2.2 p)) v.val/2)≤
          dist (graftedAreaRoot (finiteGraftedData d) G)
            (graftPiece (finiteGraftedData d) G (Sum.inr ⟨p,v⟩) (triangleSide 0 z)) := by
  obtain ⟨hd,hn,e,r,s,hs,hLeaf,hPair,hL,hV,hPort,hPoint⟩ := hrep
  let G := actualGraftRegularity q d e r s hs hq hLeaf hPair hL R.geometry.regular.metric
  let F := actualSurfaceIsometry q d e r s hs hq hLeaf hPair hL R.geometry.regular.metric
  refine ⟨G,?_⟩
  intro p v z
  have hroot : F (markedPoint q R)=graftedAreaRoot (finiteGraftedData d) G :=
    actualSurface_marked_point q d e r s hs hq hLeaf hPair hL R.geometry.regular.metric hV hPoint
  have he : e (originalChildVertex q d e p v)=Sum.inr ⟨p,v⟩ := e.apply_symm_apply _
  have hside : F (pieceMap (.inl (forgetMark q)) R.geometry.regular.metric
      (originalChildVertex q d e p v) (triangleSide (originalChildSide q d e r p v) z))=
      graftPiece (finiteGraftedData d) G (Sum.inr ⟨p,v⟩) (triangleSide 0 z) := by
    rw [actualSurface_piece,rotation_side,he,actual_child_side_rotation]
  calc
    _ ≤ dist (markedPoint q R) (pieceMap (.inl (forgetMark q)) R.geometry.regular.metric
        (originalChildVertex q d e p v) (triangleSide (originalChildSide q d e r p v) z)) :=
      actual_original_child_loop_barrier_at_route_length q d e r s hs hq hLeaf hPair hL R hd hc hV hPoint p v z
    _ = dist (F (markedPoint q R)) (F (pieceMap (.inl (forgetMark q)) R.geometry.regular.metric
        (originalChildVertex q d e p v) (triangleSide (originalChildSide q d e r p v) z))) :=
      (F.isometry.dist_eq _ _).symm
    _ = _ := by rw [hroot,hside]

theorem actual_finite_representation_child_loop_barrier (q : MarkedCode) (d : FiniteForestSeed)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hrep : FiniteMarkedForestRepresents q d)
    (hc : ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2)
    (R : FiniteRealization (forgetMark q)) :
    ∃ G : GraftMetricRegularity (finiteGraftedData d),
      ∀ (p : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 p))) (z : ℝ),
        max 0 (-cutLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-incomingLabel (.inl (d.2.2 p)) v.val/2)≤
          dist (graftedAreaRoot (finiteGraftedData d) G)
            (graftPiece (finiteGraftedData d) G (Sum.inr ⟨p,v⟩) (triangleSide 0 z)) := by
  obtain ⟨G,hG⟩ := actual_finite_representation_child_loop_barrier_at_route_length q d hq hrep hc R
  refine ⟨G,?_⟩
  intro p v z
  have hLength := (actual_decorationRouteLength_bounds d.1 d.2.1.1 d.2.1.2 hrep.1.2.2 p).2
  exact (max_le_max le_rfl (by linarith only [hLength])).trans (hG p v z)

end WP.V5.Brownian.BC.PairedSideHeight
