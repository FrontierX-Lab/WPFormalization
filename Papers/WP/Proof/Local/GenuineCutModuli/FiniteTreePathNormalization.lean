import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! A finite tree of internal degree at most two is precisely a path,
with its entire vertex set retained. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 640000

open Set Function

namespace WP.V5.BoundaryRelabelProposal

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem maximal_path_support_of_degree_le_two
    (hG : G.Connected) (hDegree : ∀ v : V,
      letI : Fintype (G.neighborSet v) := Fintype.ofFinite _
      G.degree v ≤ 2)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hMax : ∀ x y : V, ∀ q : G.Walk x y, q.IsPath → q.length ≤ p.length) :
    ∀ x : V, x ∈ p.support := by
  classical
  have hStable {x y : V} (hx : x ∈ p.support) (hxy : G.Adj x y) : y ∈ p.support := by
    by_contra hy
    by_cases hu : x = u
    · subst x
      have hq := hMax y v (SimpleGraph.Walk.cons hxy.symm p) (hp.cons hy)
      simp at hq
    by_cases hv : x = v
    · subst x
      have hq := hMax u y (p.concat hxy) (hp.concat hy hxy)
      simp at hq
    obtain ⟨i,hi,hLen⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    have hi₀ : i ≠ 0 := by
      intro hh
      subst i
      exact hu (hi.symm.trans (p.getVert_zero))
    have hi₁ : i < p.length := by
      refine lt_of_le_of_ne hLen ?_
      intro hh
      subst i
      exact hv (hi.symm.trans p.getVert_length)
    have hRank : (p.toSubgraph.neighborSet x).ncard = 2 := by
      rw [← hi]
      exact hp.ncard_neighborSet_toSubgraph_internal_eq_two hi₀ hi₁
    have hSub : p.toSubgraph.neighborSet x ⊆ G.neighborSet x :=
      fun _ h => p.toSubgraph.adj_sub h
    have hNot : y ∉ p.toSubgraph.neighborSet x := fun h =>
      hy (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert (p.toSubgraph.adj_symm h)))
    have hStrict : p.toSubgraph.neighborSet x ⊂ G.neighborSet x := by
      refine ssubset_of_subset_of_ne hSub ?_
      intro hEq
      exact hNot (hEq.symm ▸ hxy)
    have hIneq := Set.ncard_lt_ncard hStrict
    let _ : Fintype (G.neighborSet x) := Fintype.ofFinite _
    rw [hRank,SimpleGraph.ncard_neighborSet] at hIneq
    exact (Nat.not_lt_of_ge (hDegree x)) hIneq
  intro x
  have h := hG u x
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact p.start_mem_support
  | tail hReach hEdge ih => exact hStable ih hEdge

/-- A finite connected acyclic graph of maximum degree two is isomorphic
to the path graph on the same finite number of vertices. -/
theorem exists_graph_iso_pathGraph_of_tree_degree_le_two
    (hG : G.IsTree) (hDegree : ∀ v : V,
      letI : Fintype (G.neighborSet v) := Fintype.ofFinite _
      G.degree v ≤ 2) :
    Nonempty (SimpleGraph.pathGraph (Fintype.card V) ≃g G) := by
  classical
  let _ : Nonempty V := hG.connected.nonempty
  obtain ⟨u,v,p,hp,hMax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hAll := maximal_path_support_of_degree_le_two hG.connected hDegree p hp hMax
  let H := p.toSubgraph.spanningCoe
  have hSurj : Surjective (fun x : p.toSubgraph.verts => x.val) :=
    fun x => ⟨⟨x,p.mem_verts_toSubgraph.mpr (hAll x)⟩,rfl⟩
  let map : p.toSubgraph.coe →g H :=
    ⟨Subtype.val,fun {_ _} h => h⟩
  have hpC : p.toSubgraph.coe.Connected := p.toSubgraph_connected.coe
  have hC : H.Connected := SimpleGraph.Connected.map map hSurj hpC
  have hEq : H = G := by
    refine le_antisymm p.toSubgraph.spanningCoe_le ?_
    intro x y hadj
    by_contra hNo
    have hLe : H ≤ G.deleteEdges {s(x,y)} := by
      rw [← SimpleGraph.edgeSet_subset_edgeSet,SimpleGraph.edgeSet_deleteEdges]
      intro e he
      refine ⟨SimpleGraph.edgeSet_mono p.toSubgraph.spanningCoe_le he,?_⟩
      rw [mem_singleton_iff]
      intro heq
      have hXY : s(x,y) ∈ H.edgeSet := heq ▸ he
      exact hNo (H.mem_edgeSet.mp hXY)
    have hBridge := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic) hadj
    exact hBridge ((hC x y).mono hLe)
  let eqWhole : p.toSubgraph.coe ≃g G :=
    { toEquiv := Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,hSurj⟩
      map_rel_iff' := by
        intro a b
        change G.Adj a.val b.val ↔ H.Adj a.val b.val
        rw [hEq] }
  let result := hp.pathGraphIsoToSubgraph.trans eqWhole
  have hCard : p.length + 1 = Fintype.card V := by
    simpa only [Fintype.card_fin] using Fintype.card_congr result.toEquiv
  exact ⟨Eq.rec (motive := fun m _ => SimpleGraph.pathGraph m ≃g G) result hCard⟩

end WP.V5.BoundaryRelabelProposal
