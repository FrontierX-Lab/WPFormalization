import Papers.WP.Proof.RandomGeometry.V5BCNative.CompletionOriginBarrier.PhysicalLevels

/-! Infinite ORIGINAL cactus barrier proved by finite completion of EVERY
finite chain. Only the normal published finite realization source is supplied;
no infinite cactus, limit, coupling or desired-law field occurs. -/
noncomputable section
set_option maxHeartbeats 3000000
open scoped ENNReal
namespace WP.V5.Brownian.BC.CompletionOriginBarrier
open Common VertexRoot P0RootProposal RootForestGeometry RootCutGeometry FiniteChainCompletion
open OriginCactusProposal DecorationPath
open WP.V5.Brownian.BC.Geometry

lemma original_chain_cost_bound (c : Code) (R : ChainMetricRegularity c)
    (n : ℕ) (p : Fin (n+1) → RawPoint c) :
    ENNReal.ofReal (dist (glueProjection c R (p 0)) (glueProjection c R (p ⟨n,by omega⟩)))≤
      ∑ i : Fin n,linkCost c (p i.castSucc) (p i.succ) := by
  classical
  have hc : chainEDistance c (p 0) (p ⟨n,by omega⟩)≤
      ∑ i : Fin n,linkCost c (p i.castSucc) (p i.succ) := by
    unfold chainEDistance
    exact (iInf_le_of_le n (iInf_le_of_le p (by simp)))
  change ENNReal.ofReal ((chainEDistance c (p 0) (p ⟨n,by omega⟩)).toReal)≤_
  rw [ENNReal.ofReal_toReal (R.finite _ _)]
  exact hc

lemma bounded_of_depth (w : Spine 0) (h : ℕ) (v : Vertex (.inr w)) (hv : addressDepth (.inr w) v<h) :
    ∀ p : List Bool,v.val=some p → p.length<h := by
  intro p hp
  simpa only [addressDepth,hp,Option.map_some,Option.getD_some] using hv

/-- The actual arbitrary Source vertex v defines the separating tree edge.
The physical root offset cancels at the actual base cut j; it is NOT zeroed.
The bound is for the ORIGINAL whole quotient distance, allowing every chain. -/
theorem actual_original_infinite_barrier_at_route_length (F : ClassicalFiniteGeometrySource)
    (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (j : BlackPort d.1) (v u : Vertex (.inr w)) (a : List Bool)
    (hv : v.val=some a)
    (hout : ¬∃ p : List Bool,(sourcePatchVertex w d hd m.1).val=some p ∧ a.IsPrefix p)
    (hin : ∃ p : List Bool,u.val=some p ∧ a.IsPrefix p) (z : Triangle)
    (R : ChainMetricRegularity (.inr w)) :
    max 0 (-decorationRouteLength ⟨d.1,(d.2.1,m,j)⟩-
      (incomingLabel (.inr w) v-incomingLabel (.inr w) (sourcePortVertex w d hd j))/2)≤
      dist (sourceRecordedPoint w d hd m R) (pieceMap (.inr w) R u z) := by
  classical
  let A := max 0 (-decorationRouteLength ⟨d.1,(d.2.1,m,j)⟩-
    (incomingLabel (.inr w) v-incomingLabel (.inr w) (sourcePortVertex w d hd j))/2)
  let x : RawPoint (.inr w) := (sourcePatchVertex w d hd m.1,m.2.2)
  let y : RawPoint (.inr w) := (u,z)
  let H := observationDepth w d hd+addressDepth (.inr w) v+addressDepth (.inr w) u+1
  have hAll (n : ℕ) (p : Fin (n+1) → RawPoint (.inr w))
      (h0 : p 0=x) (hn : p ⟨n,by omega⟩=y) :
      ENNReal.ofReal A≤∑ i : Fin n,linkCost (.inr w) (p i.castSucc) (p i.succ) := by
    obtain ⟨h,q,hH,hStrict,hq,hCost⟩ := actual_finite_chain_completion w H n p
    have hObs : observationDepth w d hd≤h := by dsimp only [H] at hH;omega
    have hvh : addressDepth (.inr w) v<h := by dsimp only [H] at hH;omega
    have huh : addressDepth (.inr w) u<h := by dsimp only [H] at hH;omega
    let vb : BoundedVertex (.inr w) h := ⟨v,bounded_of_depth w h v hvh⟩
    let ub : BoundedVertex (.inr w) h := ⟨u,bounded_of_depth w h u huh⟩
    let Q : FiniteRealization (completion w h) := F.realize (completionStrict w h)
    have hb := actual_finite_completion_barrier_at_route_length w d hd m h hObs j
      Q R vb ub a hv hout hin z
    have he0 : q 0=(finitePatchVertex w d hd h hObs m.1,m.2.2) := by
      apply Prod.ext
      · apply Subtype.ext
        exact (hq 0).1.trans (congrArg (fun s : RawPoint (.inr w) => s.1.val) h0)
      · exact (hq 0).2.trans (congrArg Prod.snd h0)
    have hen : q ⟨n,by omega⟩=(intoFinite w h ub,z) := by
      apply Prod.ext
      · apply Subtype.ext
        exact (hq ⟨n,by omega⟩).1.trans (congrArg (fun s : RawPoint (.inr w) => s.1.val) hn)
      · exact (hq ⟨n,by omega⟩).2.trans (congrArg Prod.snd hn)
    calc
      ENNReal.ofReal A≤ENNReal.ofReal (dist
          (pieceMap (.inl (completion w h)) Q.geometry.regular.metric (finitePatchVertex w d hd h hObs m.1) m.2.2)
          (pieceMap (.inl (completion w h)) Q.geometry.regular.metric (intoFinite w h ub) z)) :=
        ENNReal.ofReal_le_ofReal hb
      _ =ENNReal.ofReal (dist (glueProjection (.inl (completion w h)) Q.geometry.regular.metric (q 0))
          (glueProjection (.inl (completion w h)) Q.geometry.regular.metric (q ⟨n,by omega⟩))) := by rw [he0,hen];rfl
      _ ≤∑ i : Fin n,linkCost (.inl (completion w h)) (q i.castSucc) (q i.succ) :=
        original_chain_cost_bound (.inl (completion w h)) Q.geometry.regular.metric n q
      _ =∑ i : Fin n,linkCost (.inr w) (p i.castSucc) (p i.succ) := hCost.symm
  have hInf : ENNReal.ofReal A≤chainEDistance (.inr w) x y := by
    unfold chainEDistance
    refine le_iInf fun n => le_iInf fun p => ?_
    split_ifs with he
    · exact hAll n p he.1 he.2
    · exact le_top
  have hA : 0≤A := le_max_left 0 _
  have hh := ENNReal.toReal_mono (R.finite x y) hInf
  change A≤(chainEDistance (.inr w) x y).toReal
  simpa only [ENNReal.toReal_ofReal hA] using hh

/-- The same original quotient bound with the earlier measurable
envelope. The exact selected-route bound implies this entry point. -/
theorem actual_original_infinite_barrier (F : ClassicalFiniteGeometrySource)
    (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (j : BlackPort d.1) (v u : Vertex (.inr w)) (a : List Bool)
    (hv : v.val=some a)
    (hout : ¬∃ p : List Bool,(sourcePatchVertex w d hd m.1).val=some p ∧ a.IsPrefix p)
    (hin : ∃ p : List Bool,u.val=some p ∧ a.IsPrefix p) (z : Triangle)
    (R : ChainMetricRegularity (.inr w)) :
    max 0 (-cutLength ⟨d.1,(d.2.1,m,j)⟩-
      (incomingLabel (.inr w) v-incomingLabel (.inr w) (sourcePortVertex w d hd j))/2)≤
      dist (sourceRecordedPoint w d hd m R) (pieceMap (.inr w) R u z) := by
  have hL := (actual_decorationRouteLength_bounds d.1 d.2.1 m hd.2.1.2.2 j).2
  exact (max_le_max le_rfl (by linarith only [hL])).trans
    (actual_original_infinite_barrier_at_route_length F w d hd m j v u a hv hout hin z R)

end WP.V5.Brownian.BC.CompletionOriginBarrier
