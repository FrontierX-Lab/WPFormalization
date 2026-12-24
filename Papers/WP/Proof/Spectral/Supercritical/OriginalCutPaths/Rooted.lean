import Papers.WP.Proof.Spectral.Supercritical.OriginalCutPaths.Sides
import Papers.WP.Proof.Spectral.Supercritical.CutTreeContraction.Mass

/-! Genuine rooted simple paths in the original actual incidence graph.
The exact side/descendant identity is proved, not a path-data field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.OriginalCutPaths
open WP.External WP.RandomGeometry.PlanarCut WP.V5.Stage1.CutTreeContraction
open Finset
open scoped Classical
variable {n r:ℕ}(D:MulticurveCutData n r)
    (hc:D.ConnectedWithin univ)(hcuts:∀e,∃U,D.IsSide e U)(root:Fin D.components)

def rootWalk (v:Fin D.components):(graph D).Walk root v:=
  Classical.choose ((graph_connected D hc root v).exists_isPath)

lemma rootWalk_path (v:Fin D.components):(rootWalk D hc root v).IsPath:=
  Classical.choose_spec ((graph_connected D hc root v).exists_isPath)

def rootPaths (v:Fin D.components):List (CutStep r):=
  walkSteps D hcuts (rootWalk D hc root v)

lemma rootPaths_path (v:Fin D.components):IsCutPath D root v (rootPaths D hc hcuts root v):=
  walkSteps_path D hcuts _

lemma rootPaths_edges_nodup (v:Fin D.components):
    ((rootPaths D hc hcuts root v).map Prod.fst).Nodup:=
  walkSteps_edges_nodup D hcuts _ (rootWalk_path D hc root v)

lemma walkSteps_edge_mem {a b:Fin D.components}(p:(graph D).Walk a b)(e:Fin r):
    e∈pathEdges (walkSteps D hcuts p) ↔edgePair D e∈p.edges:=by
  rw[pathEdges,List.mem_toFinset,←walkSteps_edgePairs D hcuts p]
  constructor
  · intro he
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  · intro he
    obtain ⟨f,hf,hfe⟩:=List.mem_map.mp he
    have heq:=(edgePair_injective D hcuts) hfe
    exact heq ▸hf

lemma rootPaths_edge_mem_iff (side:Fin r→ Finset (Fin D.components))
    (hside:∀e,D.IsSide e (side e))(hroot:∀e,root∉side e)
    (v:Fin D.components)(e:Fin r):
    e∈pathEdges (rootPaths D hc hcuts root v) ↔v∈side e:=by
  rw[rootPaths,walkSteps_edge_mem,path_edge_mem_iff_side_crossing D e (side e) (hside e) _
    (rootWalk_path D hc root v)]
  unfold Xor
  simp only [hroot e,false_and,not_false_eq_true,and_true,false_or]

/-- Full descendant weights are exactly the original selected side masses,
without valence or duplicate-boundary factors. -/
lemma rootPaths_descendant_mass (side:Fin r→ Finset (Fin D.components))
    (hside:∀e,D.IsSide e (side e))(hroot:∀e,root∉side e)
    (m:Fin D.components→ℝ)(e:Fin r):
    descendantMass D m univ (rootPaths D hc hcuts root) e=∑v∈side e,m v:=by
  unfold descendantMass
  simp_rw[rootPaths_edge_mem_iff D hc hcuts root side hside hroot]
  rw[←Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]

end WP.V5.Stage1.OriginalCutPaths
