import Papers.WP.Proof.Spectral.Supercritical.CutTreeContraction.Paths
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeGraph
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Original physical edge labels and orientation bits are recovered from
actual graph darts. List.map uses the existing total graph darts, avoiding
a new recursive path datatype or an assumed path catalogue. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.OriginalCutPaths
open WP.External WP.RandomGeometry.PlanarCut WP.V5.Stage1.CutTreeContraction
open scoped Classical
variable {n r:ℕ}(D:MulticurveCutData n r)(hcuts:∀e,∃U,D.IsSide e U)

def dartStep (d:(graph D).Dart):CutStep r:=
  let e:Fin r:=(edgePairEquiv D hcuts).symm ⟨d.edge,d.edge_mem⟩
  (e,decide (D.edgeVertex (e,1)=d.fst))

lemma dartStep_edge (d:(graph D).Dart):edgePair D (dartStep D hcuts d).1=d.edge:=by
  exact congrArg Subtype.val ((edgePairEquiv D hcuts).apply_symm_apply ⟨d.edge,d.edge_mem⟩)

lemma dartStep_endpoints (d:(graph D).Dart):
    stepSource D (dartStep D hcuts d)=d.fst ∧stepTarget D (dartStep D hcuts d)=d.snd:=by
  let e:Fin r:=(edgePairEquiv D hcuts).symm ⟨d.edge,d.edge_mem⟩
  have he:edgePair D e=d.edge:=dartStep_edge D hcuts d
  change stepSource D (e,decide (D.edgeVertex (e,1)=d.fst))=d.fst ∧
    stepTarget D (e,decide (D.edgeVertex (e,1)=d.fst))=d.snd
  change s(D.edgeVertex (e,0),D.edgeVertex (e,1))=s(d.fst,d.snd) at he
  rcases Sym2.eq_iff.mp he with ⟨h0,h1⟩|⟨h0,h1⟩
  · have hn:D.edgeVertex (e,1)≠d.fst:=by rw[h1];exact d.snd_ne_fst
    simpa only [stepSource,stepTarget,decide_eq_false_iff_not.mpr hn,Bool.false_eq_true,ite_false] using And.intro h0 h1
  · simpa only [stepSource,stepTarget,decide_eq_true_eq.mpr h1,ite_true] using And.intro h1 h0

def walkSteps {a b:Fin D.components}(p:(graph D).Walk a b):List (CutStep r):=
  p.darts.map (dartStep D hcuts)

lemma walkSteps_path {a b:Fin D.components}(p:(graph D).Walk a b):
    IsCutPath D a b (walkSteps D hcuts p):=by
  induction p with
  | nil=>exact (isCutPath_nil D _ _).mpr rfl
  | @cons a b c h p ih=>
    rw[walkSteps,SimpleGraph.Walk.darts_cons,List.map_cons]
    apply (isCutPath_cons D _ _ _ _).mpr
    have he:=dartStep_endpoints D hcuts ⟨(a,b),h⟩
    refine ⟨he.1.symm,?_⟩
    rw[he.2]
    exact ih

lemma walkSteps_length {a b:Fin D.components}(p:(graph D).Walk a b):
    (walkSteps D hcuts p).length=p.length:=by
  simp only [walkSteps,List.length_map,SimpleGraph.Walk.length_darts]

lemma walkSteps_edgePairs {a b:Fin D.components}(p:(graph D).Walk a b):
    ((walkSteps D hcuts p).map Prod.fst).map (edgePair D)=p.edges:=by
  simp only [walkSteps,List.map_map,SimpleGraph.Walk.edges_eq_map_darts]
  apply List.map_congr_left
  intro d _
  exact dartStep_edge D hcuts d

lemma walkSteps_edges_nodup {a b:Fin D.components}(p:(graph D).Walk a b)(hp:p.IsPath):
    ((walkSteps D hcuts p).map Prod.fst).Nodup:=by
  apply List.Nodup.of_map (edgePair D)
  rw[walkSteps_edgePairs]
  exact hp.isTrail.edges_nodup

end WP.V5.Stage1.OriginalCutPaths
