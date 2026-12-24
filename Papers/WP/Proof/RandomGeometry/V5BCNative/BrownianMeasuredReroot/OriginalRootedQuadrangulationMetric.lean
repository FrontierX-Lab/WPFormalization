import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRootedQuadrangulationRotation
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Graph distances on the actual rooted quadrangulation vertex orbits
are intrinsic to its rooted isomorphism class. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.RootedQuadRotation

open SimpleGraph Equiv.Perm

variable {n : ℕ}

/-- Graph adjacency reads the real endpoints of a genuine dart.
Parallel edges induce the same one-step distance. -/
def vertexGraph (q : RootedQuadRotation n) : SimpleGraph q.Vertex where
  Adj x y := x ≠ y ∧ ∃ d : QuadDart n,
    (⟦d⟧ : q.Vertex) = x ∧ (⟦quadEdgeFlip d⟧ : q.Vertex) = y
  symm := ⟨by
    rintro x y ⟨hn,d,hx,hy⟩
    exact ⟨hn.symm,quadEdgeFlip d,hy,by
      rw [show quadEdgeFlip (quadEdgeFlip d) = d from quadEdgeFlip.left_inv d,hx]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Connectivity of the actual original dart actions gives graph
connectivity on the quotient vertices. -/
theorem vertexGraph_connected (q : RootedQuadRotation n) : q.vertexGraph.Connected := by
  have : Nonempty q.Vertex := ⟨⟦q.rootDart⟧⟩
  refine ⟨?_⟩
  intro x y
  refine Quotient.inductionOn₂ x y fun d e => ?_
  have h := q.connectedDarts d e
  induction h with
  | refl => exact Reachable.refl _
  | @tail a b _ h ih =>
    rcases h with rfl | rfl
    · have he : (⟦q.rotate a⟧ : q.Vertex) = ⟦a⟧ :=
        Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl q.rotate a))
      rwa [he]
    · have hNext : q.vertexGraph.Reachable (⟦a⟧ : q.Vertex) ⟦quadEdgeFlip a⟧ := by
        by_cases he : (⟦a⟧ : q.Vertex) = ⟦quadEdgeFlip a⟧
        · rw [he]
        · exact Adj.reachable ⟨he,a,rfl,rfl⟩
      exact ih.trans hNext

namespace Iso

variable {q q' : RootedQuadRotation n} (g : Iso q q')

private theorem vertexMap_adj (x y : q.Vertex) (h : q.vertexGraph.Adj x y) :
    q'.vertexGraph.Adj (g.vertexMap x) (g.vertexMap y) := by
  obtain ⟨hn,d,hd,he⟩ := h
  refine ⟨fun h => hn (g.vertexMap_leftInverse.injective h),g.dart d,?_,?_⟩
  · rw [←hd,g.vertexMap_mk]
  · rw [←he,g.vertexMap_mk,g.flip_comm]

/-- The unique rooted map isomorphism induces the genuine graph
isomorphism of its actual vertex orbits. -/
def vertexGraphIso : q.vertexGraph ≃g q'.vertexGraph where
  toEquiv := ⟨g.vertexMap,g.symm.vertexMap,g.vertexMap_leftInverse,g.vertexMap_rightInverse⟩
  map_rel_iff' := by
    intro x y
    change q'.vertexGraph.Adj (g.vertexMap x) (g.vertexMap y) ↔ q.vertexGraph.Adj x y
    constructor
    · intro h
      have h' := g.symm.vertexMap_adj _ _ h
      rwa [g.vertexMap_leftInverse x,g.vertexMap_leftInverse y] at h'
    · exact g.vertexMap_adj x y

/-- The graph metric, including the distance between the root and a
chosen distinguished vertex, is unchanged by a rooted dart isomorphism. -/
theorem vertexMap_dist (x y : q.Vertex) :
    q'.vertexGraph.dist (g.vertexMap x) (g.vertexMap y) = q.vertexGraph.dist x y := by
  let e := g.vertexGraphIso
  have hLe {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B}
      (hC : G.Connected) (f : G →g H) (x y : A) :
      H.dist (f x) (f y) ≤ G.dist x y := by
    obtain ⟨p,hp⟩ := hC.exists_walk_length_eq_dist x y
    calc
      H.dist (f x) (f y) ≤ (p.map f).length := SimpleGraph.dist_le _
      _ = G.dist x y := by simpa using hp
  refine le_antisymm (hLe q.vertexGraph_connected e.toHom x y) ?_
  have h := hLe q'.vertexGraph_connected e.symm.toHom (e x) (e y)
  change q.vertexGraph.dist (e.symm (e x)) (e.symm (e y)) ≤ q'.vertexGraph.dist (e x) (e y) at h
  rw [RelIso.symm_apply_apply,RelIso.symm_apply_apply] at h
  exact h

end Iso
end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.RootedQuadRotation
