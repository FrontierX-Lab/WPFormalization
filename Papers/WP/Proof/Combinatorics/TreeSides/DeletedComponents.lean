import Papers.WP.Proof.Combinatorics.LeadingCut.Tree

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace WP.V5.Stage1.TreeSides
open Set WP.External WP.RandomGeometry.PlanarCut
open WP.V5.Stage1.LeadingCut

/-- Removing one edge from a connected graph leaves every vertex reachable
from at least one of its endpoints. This is proved by following an original
walk, not assumed as a component-classification interface. -/
theorem reachable_from_one_endpoint {V : Type*} (G : SimpleGraph V) (hc : G.Connected) (u v x : V) :
    (G.deleteEdges {s(u,v)}).Reachable u x ∨ (G.deleteEdges {s(u,v)}).Reachable v x := by
  have hp := hc.preconnected u x
  rw [SimpleGraph.reachable_iff_reflTransGen] at hp
  induction hp with
  | refl => exact Or.inl .rfl
  | @tail y z hp hadj ih =>
    by_cases he : s(y,z)=s(u,v)
    · rcases Sym2.eq_iff.mp he with ⟨_,hz⟩ | ⟨_,hz⟩
      · subst z
        exact Or.inr .rfl
      · subst z
        exact Or.inl .rfl
    · have hd : (G.deleteEdges {s(u,v)}).Adj y z := SimpleGraph.deleteEdges_adj.mpr
        ⟨hadj,by simpa only [Set.mem_singleton_iff] using he⟩
      exact ih.elim (fun h => Or.inl (h.trans hd.reachable)) (fun h => Or.inr (h.trans hd.reachable))

variable {n r : ℕ} (D : MulticurveCutData n r)

def deletedComponent (e : Fin r) (root : Fin D.components) : Finset (Fin D.components) := by
  classical
  exact Finset.univ.filter (fun v => ((graph D).deleteEdges {edgePair D e}).Reachable root v)

lemma mem_deletedComponent (e : Fin r) (root v : Fin D.components) :
    v ∈ deletedComponent D e root ↔ ((graph D).deleteEdges {edgePair D e}).Reachable root v := by
  classical
  simp only [deletedComponent,Finset.mem_filter,Finset.mem_univ,true_and]

lemma deletedComponent_root (e : Fin r) (root : Fin D.components) : root ∈ deletedComponent D e root :=
  (mem_deletedComponent D e root root).mpr .rfl

/-- Actual original incidence paths remain inside each deleted component. -/
theorem deletedComponent_connected (e : Fin r) (root : Fin D.components) :
    D.ConnectedWithin (deletedComponent D e root) := by
  refine ⟨⟨root,deletedComponent_root D e root⟩,?_⟩
  intro a ha b hb
  have hrootA := (mem_deletedComponent D e root a).mp ha
  have hp := hrootA.symm.trans ((mem_deletedComponent D e root b).mp hb)
  rw [SimpleGraph.reachable_iff_reflTransGen] at hp
  have lift : ∀ {b}, Relation.ReflTransGen (((graph D).deleteEdges {edgePair D e}).Adj) a b →
      (((graph D).deleteEdges {edgePair D e}).Reachable root b ∧
        Relation.ReflTransGen (D.AdjacentWithin (deletedComponent D e root)) a b) := by
    intro b path
    induction path with
    | refl => exact ⟨hrootA,.refl⟩
    | @tail y z hp hadj ih =>
      have hrootZ := ih.1.trans hadj.reachable
      have horig := (SimpleGraph.deleteEdges_adj.mp hadj).1
      exact ⟨hrootZ,ih.2.tail ⟨(mem_deletedComponent D e root y).mpr ih.1,
        (mem_deletedComponent D e root z).mpr hrootZ,horig.2⟩⟩
  exact (lift hp).2

/-- For a genuine bridge, the OTHER endpoint component is exactly the
complement, with original labels rather than an arbitrary set decoder. -/
theorem deletedComponent_complement (hc : D.ConnectedWithin Finset.univ) (e : Fin r)
    (hb : (graph D).IsBridge (edgePair D e)) :
    Finset.univ \ deletedComponent D e (D.edgeVertex (e,0))=
      deletedComponent D e (D.edgeVertex (e,1)) := by
  classical
  ext v
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,mem_deletedComponent]
  have hor := reachable_from_one_endpoint (graph D) (graph_connected D hc)
    (D.edgeVertex (e,0)) (D.edgeVertex (e,1)) v
  constructor
  · intro h0
    exact hor.resolve_left h0
  · intro h1 h0
    exact hb (h0.trans h1.symm)

end WP.V5.Stage1.TreeSides
