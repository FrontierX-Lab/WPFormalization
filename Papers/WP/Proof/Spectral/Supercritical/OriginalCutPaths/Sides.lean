import Papers.WP.Proof.Spectral.Supercritical.OriginalCutPaths.Steps
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeGenus

/-! A simple original incidence path uses a separating physical edge
exactly when its endpoints lie on opposite actual sides. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.OriginalCutPaths
open WP.External WP.RandomGeometry.PlanarCut
open scoped Classical
variable {n r:ℕ}(D:MulticurveCutData n r)

lemma path_edge_mem_iff_side_crossing (e:Fin r)(U:Finset (Fin D.components))(hU:D.IsSide e U)
    {a b:Fin D.components}(p:(graph D).Walk a b)(hp:p.IsPath):
    edgePair D e∈p.edges ↔Xor (a∈U) (b∈U):=by
  induction p with
  | nil=>simp only [SimpleGraph.Walk.edges_nil,List.not_mem_nil,xor_self]
  | @cons a c b hab p ih=>
    have hpt:=(SimpleGraph.Walk.cons_isPath_iff hab p).mp hp |>.1
    have hit:=ih hpt
    by_cases he:edgePair D e=s(a,c)
    · have hnot:edgePair D e∉p.edges:=by
        rw[he]
        exact (SimpleGraph.Walk.isTrail_cons hab p).mp hp.isTrail |>.2
      have hsame:(c∈U ↔b∈U):=by
        have hn:¬Xor (c∈U) (b∈U):=fun h=>hnot (hit.mpr h)
        unfold Xor at hn
        tauto
      have hx:Xor (a∈U) (c∈U):=by
        have hh:=side_crossing D e U hU
        change s(D.edgeVertex (e,0),D.edgeVertex (e,1))=s(a,c) at he
        rcases Sym2.eq_iff.mp he with ⟨h0,h1⟩|⟨h0,h1⟩
        · exact h0 ▸ h1 ▸ hh
        · exact (h1 ▸ h0 ▸ hh).symm
      rw[SimpleGraph.Walk.edges_cons,List.mem_cons]
      simp only [he,true_or,true_iff]
      unfold Xor at *
      tauto
    · have hd:((graph D).deleteEdges {edgePair D e}).Adj a c:=
        SimpleGraph.deleteEdges_adj.mpr ⟨hab,by simpa only [Set.mem_singleton_iff] using Ne.symm he⟩
      have hsame:=mem_iff_of_adj_delete D e U hU hd
      rw[SimpleGraph.Walk.edges_cons,List.mem_cons]
      simp only [he,false_or]
      rw[hit]
      unfold Xor at *
      tauto

end WP.V5.Stage1.OriginalCutPaths
