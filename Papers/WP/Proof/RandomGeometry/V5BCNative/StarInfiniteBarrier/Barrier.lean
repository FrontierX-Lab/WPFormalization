import Papers.WP.Proof.RandomGeometry.V5BCNative.StarInfiniteBarrier.FiniteCoding

/-! OWN whole infinite full-q child barrier, by literal finite completion
of EVERY finite chain. The deterministic base-coding target is an explicit
pending mature input; it contains no barrier or current-paper limit. -/
noncomputable section
set_option maxHeartbeats 3000000
open scoped ENNReal
namespace WP.V5.Brownian.BC.StarInfiniteBarrier
open Common VertexRoot FirstCut HeadBlob StarPrefixCarrier StarPrefixGluing
open StarFiniteCompletion StarAddressCompletion PairedSideHeight FiniteChainCompletion
open FiniteAnySidePriorProposal FiniteUniformRootMark FiniteForestCodingProposal DecorationPath
open WP.V5.Brownian.BC.Geometry

lemma graft_chain_cost_bound (g : GraftedData) (G : GraftMetricRegularity g)
    (n : ℕ) (p : Fin (n+1) → GraftRawPoint g) :
    ENNReal.ofReal (dist (graftProjection g G (p 0)) (graftProjection g G (p ⟨n,by omega⟩)))≤
      ∑ i : Fin n,graftedLinkCost g (p i.castSucc) (p i.succ) := by
  classical
  have hc : graftedChainEDistance g (p 0) (p ⟨n,by omega⟩)≤
      ∑ i : Fin n,graftedLinkCost g (p i.castSucc) (p i.succ) := by
    unfold graftedChainEDistance
    exact iInf_le_of_le n (iInf_le_of_le p (by simp))
  change ENNReal.ofReal ((graftedChainEDistance g (p 0) (p ⟨n,by omega⟩)).toReal)≤_
  rw [ENNReal.ofReal_toReal (G.finite _ _)]
  exact hc

lemma actual_finite_completion_barrier_at_route_length (C : PriorFiniteForestBaseCodingTarget)
    (F : ClassicalFiniteGeometrySource) (d : InfiniteStarSeed)
    (hb : BlobPatchCell d.1 d.2.1.1)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2) (h : ℕ) :
    ∃ G : GraftMetricRegularity
      (starData d (finiteChildCode (completion (halfSpineGeometry d.2.2.2.2) h))),
      ∀ (p : BlackPort d.1)
        (v : RealChildVertex ((starData d (finiteChildCode
          (completion (halfSpineGeometry d.2.2.2.2) h))).children p))
        (y : GraftRawPoint (starData d (finiteChildCode
          (completion (halfSpineGeometry d.2.2.2.2) h)))),
        PortBelow _ p (v.val.val.getD []) y.1 →
        max 0 (-decorationRouteLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-
          incomingLabel ((starData d (finiteChildCode
            (completion (halfSpineGeometry d.2.2.2.2) h))).children p) v.val/2)≤
          dist (graftedAreaRoot _ G) (graftProjection _ G y) := by
  let df := finiteSeed d (completion (halfSpineGeometry d.2.2.2.2) h)
  have hf := actual_all_completion_children_strict d ho h
  obtain ⟨q,hq,hr⟩ := actual_full_finite_coding C df hb hf
  let R : FiniteRealization (forgetMark q) := F.realize ⟨forgetMark q,hq⟩
  obtain ⟨G,hG⟩ := actual_finite_representation_child_barrier_at_route_length q df hq hr hf R
  let B : GraftedData → Prop := fun g =>
    ∃ K : GraftMetricRegularity g,
      ∀ (p : BlackPort g.patch) (v : RealChildVertex (g.children p)) (y : GraftRawPoint g),
        PortBelow g p (v.val.val.getD []) y.1 →
        max 0 (-decorationRouteLength ⟨g.patch,(g.angles,g.mark,p)⟩-incomingLabel (g.children p) v.val/2)≤
          dist (graftedAreaRoot g K) (graftProjection g K y)
  change B (starData d (finiteChildCode (completion (halfSpineGeometry d.2.2.2.2) h)))
  rw [starData_finite]
  exact ⟨G,hG⟩

lemma actual_finite_completion_barrier (C : PriorFiniteForestBaseCodingTarget)
    (F : ClassicalFiniteGeometrySource) (d : InfiniteStarSeed)
    (hb : BlobPatchCell d.1 d.2.1.1)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2) (h : ℕ) :
    ∃ G : GraftMetricRegularity
      (starData d (finiteChildCode (completion (halfSpineGeometry d.2.2.2.2) h))),
      ∀ (p : BlackPort d.1)
        (v : RealChildVertex ((starData d (finiteChildCode
          (completion (halfSpineGeometry d.2.2.2.2) h))).children p))
        (y : GraftRawPoint (starData d (finiteChildCode
          (completion (halfSpineGeometry d.2.2.2.2) h)))),
        PortBelow _ p (v.val.val.getD []) y.1 →
        max 0 (-cutLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-
          incomingLabel ((starData d (finiteChildCode
            (completion (halfSpineGeometry d.2.2.2.2) h))).children p) v.val/2)≤
          dist (graftedAreaRoot _ G) (graftProjection _ G y) := by
  obtain ⟨G,hG⟩ := actual_finite_completion_barrier_at_route_length C F d hb ho h
  refine ⟨G,?_⟩
  intro p v y hy
  have hLength := (actual_decorationRouteLength_bounds d.1 d.2.1.1 d.2.1.2 hb.2.2 p).2
  exact (max_le_max le_rfl (by linarith only [hLength])).trans (hG p v y hy)


/-- SAME full infinite graft, ALL black ports and ALL descendant points.
The label is local to the actual child and the full root offset is retained
in the literal ell_dec. No midpoint=farthest or root offset0 is used. -/
theorem actual_infinite_star_child_barrier_at_route_length (C : PriorFiniteForestBaseCodingTarget)
    (F : ClassicalFiniteGeometrySource) (d : InfiniteStarSeed)
    (hb : BlobPatchCell d.1 d.2.1.1)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2)
    (G : GraftMetricRegularity (infiniteGraftedData d))
    (p : BlackPort d.1) (v : RealChildVertex ((infiniteGraftedData d).children p))
    (y : GraftRawPoint (infiniteGraftedData d))
    (hy : PortBelow (infiniteGraftedData d) p (v.val.val.getD []) y.1) :
    max 0 (-decorationRouteLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-
      incomingLabel ((infiniteGraftedData d).children p) v.val/2)≤
      dist (graftedAreaRoot (infiniteGraftedData d) G)
        (graftProjection (infiniteGraftedData d) G y) := by
  classical
  let w := halfSpineGeometry d.2.2.2.2
  let a := v.val.val.getD []
  have hv : v.val.val=some a := RootForestEdges.real_child_address _ v
  let u : GraftVertex (infiniteGraftedData d) := Sum.inr ⟨p,v⟩
  let A := max 0 (-decorationRouteLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-
    incomingLabel ((infiniteGraftedData d).children p) v.val/2)
  let x : GraftRawPoint (infiniteGraftedData d) := (Sum.inl d.2.1.2.1,d.2.1.2.2.2)
  let H := vertexDepth (infiniteGraftedData d) u+1
  have hAll (n : ℕ) (chain : Fin (n+1) → GraftRawPoint (infiniteGraftedData d))
      (h0 : chain 0=x) (hn : chain ⟨n,by omega⟩=y) :
      ENNReal.ofReal A≤∑ i : Fin n,graftedLinkCost (infiniteGraftedData d)
        (chain i.castSucc) (chain i.succ) := by
    obtain ⟨h,q,hH,_hStrict,hpoint,htag,_hLabels,_hLocal,_hout,hCost⟩ :=
      actual_infinite_star_addressed_chain_completion d H n chain
    let gf := starData d (finiteChildCode (completion w h))
    have hu : ¬ActiveBelow d (infiniteChildCode d.2.2.2.2) (spinePath w h) u :=
      actual_depth_excludes_active_tail d h u (by dsimp only [H] at hH;omega)
    let uf : GraftVertex gf := intoFinite d (completion w h) h .nil (actual_completion_decode w h) u hu
    have hat : StarAddressCompletion.vertexAddress gf uf=Sum.inr (p,some a) := by
      calc
        _ = StarAddressCompletion.vertexAddress (infiniteGraftedData d) u :=
          actual_intoFinite_address d (completion w h) h .nil (actual_completion_decode w h) u hu
        _ = _ := by simp only [u,StarAddressCompletion.vertexAddress,Sum.elim_inr,hv];rfl
    obtain ⟨vf,huf,hvf⟩ := realChild_of_address gf p a uf hat
    have hlabel : incomingLabel (gf.children p) vf.val=
        incomingLabel ((infiniteGraftedData d).children p) v.val := by
      have hh := actual_intoFinite_label d (completion w h) h .nil (actual_completion_decode w h) u hu
      change localChildLabel gf uf=_ at hh
      rw [huf] at hh
      exact hh
    obtain ⟨Gf,hGf⟩ := actual_finite_completion_barrier_at_route_length C F d hb ho h
    have hq0 : q 0=(Sum.inl d.2.1.2.1,d.2.1.2.2.2) := by
      apply Prod.ext
      · apply vertexAddress_injective gf
        exact (htag 0).trans (congrArg (fun z : GraftRawPoint (infiniteGraftedData d) =>
          StarAddressCompletion.vertexAddress (infiniteGraftedData d) z.1) h0)
      · exact (hpoint 0).trans (congrArg Prod.snd h0)
    have hqy : PortBelow gf p a (q ⟨n,by omega⟩).1 := by
      obtain ⟨b,hb,hpre⟩ := (portBelow_iff_address (infiniteGraftedData d) p a y.1).mp hy
      apply (portBelow_iff_address gf p a _).mpr
      exact ⟨b,((htag ⟨n,by omega⟩).trans
        (congrArg (fun z : GraftRawPoint (infiniteGraftedData d) =>
          StarAddressCompletion.vertexAddress (infiniteGraftedData d) z.1) hn)).trans hb,hpre⟩
    have hbound : A≤dist (graftedAreaRoot gf Gf) (graftProjection gf Gf (q ⟨n,by omega⟩)) := by
      have hh := hGf p vf (q ⟨n,by omega⟩)
      rw [hvf,Option.getD_some,hlabel] at hh
      exact hh hqy
    calc
      ENNReal.ofReal A≤ENNReal.ofReal (dist (graftedAreaRoot gf Gf)
          (graftProjection gf Gf (q ⟨n,by omega⟩))) := ENNReal.ofReal_le_ofReal hbound
      _ = ENNReal.ofReal (dist (graftProjection gf Gf (q 0))
          (graftProjection gf Gf (q ⟨n,by omega⟩))) := by rw [hq0];rfl
      _ ≤∑ i : Fin n,graftedLinkCost gf (q i.castSucc) (q i.succ) := graft_chain_cost_bound gf Gf n q
      _ = _ := hCost.symm
  have hInf : ENNReal.ofReal A≤graftedChainEDistance (infiniteGraftedData d) x y := by
    unfold graftedChainEDistance
    refine le_iInf fun n => le_iInf fun chain => ?_
    split_ifs with he
    · exact hAll n chain he.1 he.2
    · exact le_top
  change A≤(graftedChainEDistance (infiniteGraftedData d) x y).toReal
  have hA : 0≤A := le_max_left 0 _
  have hh := ENNReal.toReal_mono (G.finite x y) hInf
  rw [ENNReal.toReal_ofReal hA] at hh
  exact hh

theorem actual_infinite_star_child_barrier (C : PriorFiniteForestBaseCodingTarget)
    (F : ClassicalFiniteGeometrySource) (d : InfiniteStarSeed)
    (hb : BlobPatchCell d.1 d.2.1.1)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2)
    (G : GraftMetricRegularity (infiniteGraftedData d))
    (p : BlackPort d.1) (v : RealChildVertex ((infiniteGraftedData d).children p))
    (y : GraftRawPoint (infiniteGraftedData d))
    (hy : PortBelow (infiniteGraftedData d) p (v.val.val.getD []) y.1) :
    max 0 (-cutLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-
      incomingLabel ((infiniteGraftedData d).children p) v.val/2)≤
      dist (graftedAreaRoot (infiniteGraftedData d) G)
        (graftProjection (infiniteGraftedData d) G y) := by
  have hLength := (actual_decorationRouteLength_bounds d.1 d.2.1.1 d.2.1.2 hb.2.2 p).2
  exact (max_le_max le_rfl (by linarith only [hLength])).trans
    (actual_infinite_star_child_barrier_at_route_length C F d hb ho G p v y hy)


end WP.V5.Brownian.BC.StarInfiniteBarrier
