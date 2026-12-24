import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadBlob.Separator
import Mathlib.Data.Set.Finite.List

noncomputable section
namespace WP.V5.Brownian.BC.HeadBlob
open WP.V5.Brownian.BC.Geometry CyclicReroot FirstCut Common Set

/-- The literal existing `trace` fold, begun at its actual stored state. -/
def traceFrom (c : Code) (z : TraceState × ℝ) (p : List Bool) :
    Option (TraceState × ℝ) :=
  p.foldl (fun state b => state.bind (fun q =>
    (nextState c b q.1).map (fun r => (r.1,q.2+r.2)))) (some z)

theorem trace_append (c : Code) (p q : List Bool) (z : TraceState × ℝ)
    (hp : trace c p = some z) : trace c (p ++ q) = traceFrom c z q := by
  simp only [trace,List.foldl_append] at hp ⊢
  rw [hp]
  rfl

theorem traceFrom_finite_isSome (c : Code) (t : AngleTree) (L : ℝ) (p : List Bool) :
    (traceFrom c (.finite t,L) p).isSome = (treeAfter t p).isSome := by
  induction p generalizing t L with
  | nil => rfl
  | cons b p ih =>
    cases t with
    | nil =>
      simp only [traceFrom,treeAfter,List.foldl_cons,nextState,treeChild,
        Option.bind_some,Option.map_none]
      rw [List.foldl_fixed' (fun _ => rfl),List.foldl_fixed' (fun _ => rfl)]
      rfl
    | node ab l r =>
      cases b
      · simpa [traceFrom,treeAfter,List.foldl_cons,nextState,treeChild] using
          ih l (L + leftLabelIncrement ab.1 ab.2)
      · simpa [traceFrom,treeAfter,List.foldl_cons,nextState,treeChild] using
          ih r (L + rightLabelIncrement ab.1 ab.2)

theorem treeAfter_length (t : AngleTree) (p : List Bool)
    (hp : (treeAfter t p).isSome) : p.length ≤ t.height := by
  induction p generalizing t with
  | nil => simp
  | cons b p ih =>
    cases t with
    | nil =>
      simp only [treeAfter,List.foldl_cons,treeChild,Option.bind_some] at hp
      rw [List.foldl_fixed' (fun _ => rfl)] at hp
      cases hp
    | node ab l r =>
      cases b
      · have hh : (treeAfter l p).isSome := by
          simpa [treeAfter,List.foldl_cons,treeChild] using hp
        have := ih l hh
        simp only [List.length_cons,BinaryTree.height]
        omega
      · have hh : (treeAfter r p).isSome := by
          simpa [treeAfter,List.foldl_cons,treeChild] using hp
        have := ih r hh
        simp only [List.length_cons,BinaryTree.height]
        omega

/-- Finite actual side trees have only finitely many valid descendant paths. -/
theorem finite_tree_paths (t : AngleTree) :
    Set.Finite {p : List Bool | (treeAfter t p).isSome} := by
  have hb : Set.Finite {p : List Bool | p.length ≤ t.height} := by
    exact List.finite_length_le Bool t.height
  exact hb.subset (fun p hp => treeAfter_length t p hp)

theorem finite_valid_descendants (c : Code) (a : List Bool) (t : AngleTree) (L : ℝ)
    (ha : trace c a = some (.finite t,L)) :
    Set.Finite {p : List Bool | ValidAddress c (a ++ p)} := by
  apply (finite_tree_paths t).subset
  intro p hp
  change (trace c (a ++ p)).isSome at hp
  rw [trace_append c a p _ ha,traceFrom_finite_isSome] at hp
  exact hp

end WP.V5.Brownian.BC.HeadBlob
