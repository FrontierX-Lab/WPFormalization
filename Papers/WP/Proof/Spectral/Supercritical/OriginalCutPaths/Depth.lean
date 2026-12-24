import Papers.WP.Proof.Spectral.Supercritical.OriginalCutPaths.Rooted

/-! A simple root path stays in one actual root branch after its first
edge; branch cardinality therefore gives the true logarithmic depth. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.OriginalCutPaths
open WP.External WP.RandomGeometry.PlanarCut WP.V5.Stage1.CutTreeContraction Finset
open scoped Classical
variable {n r:ℕ}(D:MulticurveCutData n r)

lemma simple_root_path_length_bound
    (hcuts:∀e,∃U,D.IsSide e U)(root:Fin D.components)
    (side:Fin r→ Finset (Fin D.components))(hside:∀e,D.IsSide e (side e))
    (hroot:∀e,root∉side e)(K:ℝ)(hK0:0≤ K)(hcard:∀e,((side e).card:ℝ)≤ K)
    {v:Fin D.components}(p:(graph D).Walk root v)(hp:p.IsPath):
    (p.length:ℝ)≤ K:=by
  cases p with
  | nil=>simpa only [SimpleGraph.Walk.length_nil,Nat.cast_zero] using hK0
  | @cons root y v hab p=>
    have hpt:=(SimpleGraph.Walk.cons_isPath_iff hab p).mp hp |>.1
    let d:(graph D).Dart:=⟨(root,y),hab⟩
    let e:Fin r:=(dartStep D hcuts d).1
    have he:edgePair D e=s(root,y):=dartStep_edge D hcuts d
    have hnot:edgePair D e∉p.edges:=by
      rw[he]
      exact (SimpleGraph.Walk.isTrail_cons hab p).mp hp.isTrail |>.2
    have hy:y∈side e:=by
      have hx:Xor (root∈side e) (y∈side e):=by
        have hh:=side_crossing D e (side e) (hside e)
        change s(D.edgeVertex (e,0),D.edgeVertex (e,1))=s(root,y) at he
        rcases Sym2.eq_iff.mp he with ⟨h0,h1⟩|⟨h0,h1⟩
        · exact h0 ▸h1 ▸hh
        · exact (h1 ▸h0 ▸hh).symm
      unfold Xor at hx
      have hn:=hroot e
      tauto
    have hsub:p.support.toFinset⊆side e:=by
      intro w hw
      have hwp:w∈p.support:=List.mem_toFinset.mp hw
      have hprefix:edgePair D e∉(p.takeUntil w hwp).edges:=by
        intro hh
        exact hnot (p.edges_takeUntil_subset_edges hwp hh)
      have hr:=((p.takeUntil w hwp).toDeleteEdge _ hprefix).reachable
      exact (mem_iff_of_reachable_delete D e (side e) (hside e) hr).mp hy
    have hlen:p.length+1≤(side e).card:=by
      calc
        _=p.support.length:= (SimpleGraph.Walk.length_support p).symm
        _=p.support.toFinset.card:=(List.toFinset_card_of_nodup hpt.support_nodup).symm
        _≤_:=Finset.card_le_card hsub
    have hlenR:((SimpleGraph.Walk.cons hab p).length:ℝ)≤((side e).card:ℝ):=by
      simpa only [SimpleGraph.Walk.length_cons] using (show ((p.length+1:ℕ):ℝ)≤((side e).card:ℝ) by exact_mod_cast hlen)
    exact hlenR.trans (hcard e)

lemma rootPaths_length_bound (hc:D.ConnectedWithin univ)(hcuts:∀e,∃U,D.IsSide e U)
    (root:Fin D.components)(side:Fin r→ Finset (Fin D.components))
    (hside:∀e,D.IsSide e (side e))(hroot:∀e,root∉side e)
    (K:ℝ)(hK0:0≤ K)(hcard:∀e,((side e).card:ℝ)≤ K)(v:Fin D.components):
    ((rootPaths D hc hcuts root v).length:ℝ)≤ K:=by
  change ((walkSteps D hcuts (rootWalk D hc root v)).length:ℝ)≤ K
  rw[walkSteps_length]
  exact simple_root_path_length_bound D hcuts root side hside hroot K hK0 hcard _ (rootWalk_path D hc root v)

end WP.V5.Stage1.OriginalCutPaths
