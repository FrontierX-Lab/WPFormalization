import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Depth bounds on the far side of a genuine tree edge. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open SimpleGraph

universe u
variable {A : Type u} (G : SimpleGraph A) (a b : A)

local notation "J" => G.deleteEdges {s(a,b)}

private theorem walk_crossing_length_ge (hG : G.Connected) (hab : ¬ (J).Reachable a b)
    {x y : A} (w : G.Walk x y) :
    (J).Reachable a x → ¬ (J).Reachable a y → G.dist x a + 1 ≤ w.length := by
  classical
  induction w with
  | nil => exact fun h hn => (hn h).elim
  | @cons x z y h w ih =>
    intro hX hY
    rw [SimpleGraph.Walk.length_cons]
    by_cases hJ : (J).Adj x z
    · have hZ := hX.trans hJ.reachable
      have hDistance := hG.dist_triangle (u := x) (v := z) (w := a)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at hDistance
      have hTail := ih hZ hY
      omega
    · have hPair : s(x,z) = s(a,b) := by
        by_contra hn
        exact hJ (deleteEdges_adj.mpr ⟨h,by simpa only [Set.mem_singleton_iff] using hn⟩)
      rcases Sym2.eq_iff.mp hPair with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · rw [SimpleGraph.dist_self]
        omega
      · exact (hab hX).elim

/-- Every vertex on the far side of a deleted bridge has depth at
least one more than its near endpoint, measured from any root on the
near side in the original graph. -/
theorem tree_distance_ge_across_bridge (hG : G.IsTree) (hAdj : G.Adj a b)
    {x y : A} (hx : (J).Reachable a x) (hy : ¬ (J).Reachable a y) :
    G.dist x a + 1 ≤ G.dist x y := by
  have hBridge : ¬ (J).Reachable a b :=
    isBridge_iff.mp ((isAcyclic_iff_forall_isBridge.mp hG.isAcyclic) hAdj)
  obtain ⟨w,hw⟩ := hG.connected.exists_walk_length_eq_dist x y
  rw [←hw]
  exact walk_crossing_length_ge G a b hG.connected hBridge w hx hy

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
