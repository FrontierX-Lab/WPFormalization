import Papers.WP.Proof.RandomGeometry.V5BCNative.PairedSideHeight.Crossing
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonBallChains.Weighted

/-! Actual full-graft chain crossing -> metric barrier. The final finite
paper adapter consumes the PROVED whole-loop bound, with no barrier field. -/
noncomputable section
open scoped ENNReal
namespace WP.V5.Brownian.BC.PairedSideHeight
open Common VertexRoot HeadBlob RootForestEdges DecorationPath
open FiniteAnySidePriorProposal FiniteUniformRootMark FiniteForestCuts
open WP.V5.Brownian.BC.Geometry CyclicReroot

lemma nonfirst_child_parent (t : FiniteTree) (v : RealChildVertex (.inl t))
    (hn : v.val.val≠some []) :
    ∃ (a : List Bool) (b : Bool) (u : RealChildVertex (.inl t)),
      u.val.val=some a ∧ v.val.val=some (a++[b]) := by
  obtain ⟨u,k,hp⟩ := finite_real_incoming_partner t v.val v.property
  have hu : u.val≠none := fun he => hn (paired_to_none _ _ _ _ _ he hp)
  rcases hp with hp | hp
  · obtain ⟨_,c,huc,hroot | hchild⟩ := hp
    · exact False.elim (v.property hroot.2.1)
    · obtain ⟨a,b,_,_,hj⟩ := hchild
      cases b <;> norm_num at hj
  · obtain ⟨_,c,hvc,hroot | hchild⟩ := hp
    · exact False.elim (hu hroot.2.1)
    · obtain ⟨a,b,hc,hua,hk⟩ := hchild
      exact ⟨a,b,⟨u,hu⟩,hua,hvc.trans (congrArg some hc)⟩

lemma projection_dist_le_link (g : GraftedData) (G : GraftMetricRegularity g)
    (x y : GraftRawPoint g) (h : graftedLinkCost g x y≠∞) :
    dist (graftProjection g G x) (graftProjection g G y)≤(graftedLinkCost g x y).toReal :=
  ENNReal.toReal_mono h (DecorationPath.chainEDistance_le_link g x y)

/-- Pure finite-chain deduction on the SAME literal graft. This auxiliary
loop premise is supplied by the OWN final original finite recipe below. -/
lemma loop_barrier_to_below (g : GraftedData) (G : GraftMetricRegularity g)
    (p : BlackPort g.patch) (a : List Bool) (b : Bool)
    (u v : RealChildVertex (g.children p)) (hu : u.val.val=some a) (hv : v.val.val=some (a++[b]))
    (B : ℝ) (hB : 0≤B)
    (hLoop : ∀ z : ℝ,B≤dist (graftedAreaRoot g G) (graftPiece g G (Sum.inr ⟨p,v⟩) (triangleSide 0 z)))
    (y : GraftRawPoint g) (hy : PortBelow g p (a++[b]) y.1) :
    B≤dist (graftedAreaRoot g G) (graftProjection g G y) := by
  classical
  let root : GraftRawPoint g := (Sum.inl g.mark.1,g.mark.2.2)
  have hE : ENNReal.ofReal B≤graftedChainEDistance g root y := by
    unfold graftedChainEDistance
    refine le_iInf fun n => le_iInf fun q => ?_
    split_ifs with he
    · by_cases hc : (∑ i : Fin n,graftedLinkCost g (q i.castSucc) (q i.succ))=∞
      · rw [hc]
        exact le_top
      · have h0 : ¬PortBelow g p (a++[b]) (q 0).1 := by
          rw [he.1]
          exact portBelow_root_false g p _ g.mark.1
        have hn : PortBelow g p (a++[b]) (q ⟨n,by omega⟩).1 := he.2 ▸ hy
        obtain ⟨i,hx,hy⟩ := chain_has_first_crossing n (fun i => PortBelow g p (a++[b]) (q i).1) h0 hn
        have hlinks := ENNReal.sum_ne_top.mp hc
        have hlink := hlinks i (Finset.mem_univ i)
        have hneq : (q i.castSucc).1≠(q i.succ).1 := fun h => hx (h.symm ▸ hy)
        have hglue : graftedGluePair g (q i.castSucc) (q i.succ) ∨ graftedGluePair g (q i.succ) (q i.castSucc) := by
          by_contra hng
          exact hlink (by simp [graftedLinkCost,hng,hneq])
        obtain ⟨z,hz⟩ := actual_glue_crossing_child_side g p a b u v hu hv _ _ hglue hx hy
        have hl := hLoop z
        change B≤dist (graftedAreaRoot g G) (graftProjection g G (Sum.inr ⟨p,v⟩,triangleSide 0 z)) at hl
        rw [←hz] at hl
        have hs := CommonBallChains.finite_chain_split_distance_le_sum n
          (fun j => graftProjection g G (q j))
          (fun j => (graftedLinkCost g (q j.castSucc) (q j.succ)).toReal)
          (fun j => projection_dist_le_link g G _ _ (hlinks j (Finset.mem_univ j))) i.succ
        rw [←ENNReal.toReal_sum hlinks] at hs
        have hroot : graftProjection g G (q 0)=graftedAreaRoot g G := by rw [he.1];rfl
        rw [hroot] at hs
        have hh : B≤(∑ j : Fin n,graftedLinkCost g (q j.castSucc) (q j.succ)).toReal := by
          linarith [dist_nonneg (x := graftProjection g G (q i.succ)) (y := graftProjection g G (q ⟨n,by omega⟩))]
        simpa only [ENNReal.ofReal_toReal hc] using ENNReal.ofReal_le_ofReal hh
    · exact le_top
  change B≤(graftedChainEDistance g root y).toReal
  simpa only [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono (G.finite root y) hE

/-- COMPLETE finite actual child-cone barrier. The one target metric comes
from the SAME original strict Code/full representation. No cactus or desired
coupling/limit is put into a source field. Every point beyond the edge is kept. -/
theorem actual_finite_representation_child_barrier_at_route_length (q : MarkedCode) (d : FiniteForestSeed)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hrep : FiniteMarkedForestRepresents q d)
    (hc : ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2)
    (R : FiniteRealization (forgetMark q)) :
    ∃ G : GraftMetricRegularity (finiteGraftedData d),
      ∀ (p : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 p))) (y : GraftRawPoint (finiteGraftedData d)),
        PortBelow (finiteGraftedData d) p (v.val.val.getD []) y.1 →
        max 0 (-decorationRouteLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-incomingLabel (.inl (d.2.2 p)) v.val/2)≤
          dist (graftedAreaRoot (finiteGraftedData d) G) (graftProjection (finiteGraftedData d) G y) := by
  obtain ⟨G,hG⟩ := actual_finite_representation_child_loop_barrier_at_route_length q d hq hrep hc R
  refine ⟨G,?_⟩
  intro p v y hy
  by_cases hn : v.val.val=some []
  · have hL : incomingLabel (.inl (d.2.2 p)) v.val=0 := by simp [incomingLabel,hn,trace]
    rw [hL,zero_div,sub_zero,max_eq_left (neg_nonpos.mpr
      (actual_decorationRouteLength_bounds d.1 d.2.1.1 d.2.1.2 hrep.1.2.2 p).1)]
    exact dist_nonneg
  · obtain ⟨a,b,u,hu,hv⟩ := nonfirst_child_parent (d.2.2 p) v hn
    have haddr : v.val.val.getD []=a++[b] := by rw [hv];rfl
    rw [haddr] at hy
    exact loop_barrier_to_below (finiteGraftedData d) G p a b u v hu hv _ (le_max_left _ _) (hG p v) y hy

theorem actual_finite_representation_child_barrier (q : MarkedCode) (d : FiniteForestSeed)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hrep : FiniteMarkedForestRepresents q d)
    (hc : ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2)
    (R : FiniteRealization (forgetMark q)) :
    ∃ G : GraftMetricRegularity (finiteGraftedData d),
      ∀ (p : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 p))) (y : GraftRawPoint (finiteGraftedData d)),
        PortBelow (finiteGraftedData d) p (v.val.val.getD []) y.1 →
        max 0 (-cutLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-incomingLabel (.inl (d.2.2 p)) v.val/2)≤
          dist (graftedAreaRoot (finiteGraftedData d) G) (graftProjection (finiteGraftedData d) G y) := by
  obtain ⟨G,hG⟩ := actual_finite_representation_child_barrier_at_route_length q d hq hrep hc R
  refine ⟨G,?_⟩
  intro p v y hy
  have hLength := (actual_decorationRouteLength_bounds d.1 d.2.1.1 d.2.1.2 hrep.1.2.2 p).2
  exact (max_le_max le_rfl (by linarith only [hLength])).trans (hG p v y hy)

/-- Exact paper -6r-2ell_dec threshold, for EVERY point beyond that actual
finite child edge and the SAME single metric, including epsilon0/1. -/
theorem actual_finite_representation_child_exclusion (q : MarkedCode) (d : FiniteForestSeed)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hrep : FiniteMarkedForestRepresents q d)
    (hc : ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2)
    (R : FiniteRealization (forgetMark q)) :
    ∃ G : GraftMetricRegularity (finiteGraftedData d),
      ∀ (p : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 p)))
        (y : GraftRawPoint (finiteGraftedData d)) (r : ℝ),0<r →
        PortBelow (finiteGraftedData d) p (v.val.val.getD []) y.1 →
        incomingLabel (.inl (d.2.2 p)) v.val < -6*r-2*cutLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩ →
        3*r<dist (graftedAreaRoot (finiteGraftedData d) G) (graftProjection (finiteGraftedData d) G y) := by
  obtain ⟨G,hG⟩ := actual_finite_representation_child_barrier q d hq hrep hc R
  refine ⟨G,?_⟩
  intro p v y r _hr hy hL
  have hh : 3*r < -cutLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-incomingLabel (.inl (d.2.2 p)) v.val/2 := by linarith
  exact hh.trans_le ((le_max_right 0 _).trans (hG p v y hy))

end WP.V5.Brownian.BC.PairedSideHeight
