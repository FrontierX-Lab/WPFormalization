import Papers.WP.Proof.Topology.FiniteGraph.RootedFreePresentation

/-! The prescribed physical closing paths of a three-edge graph identify
the two exact surviving generators when one edge is used for routing. -/

noncomputable section
set_option autoImplicit false

open Set Topology RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]
  [CWComplex.Finite (univ : Set X)] [PreconnectedSpace X] {x : X}
  (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))

include hhigh in
/-- Routing one edge of a genuine three-edge graph along itself makes the
remaining two literal edge loops generate the graph's fundamental group. -/
theorem cwRoutedGenerator_closure_three_edges_omit
    (E : Fin 3 ≃ Edge (X := X)) (P : ∀ v : Vertex (X := X), Path x (vertexPoint v))
    (hTree : P (rightVertex (E 0)) =
      (P (leftVertex (E 0))).trans (orientedEdgePath (E 0))) :
    Subgroup.closure
      ({cwRoutedGenerator P (E 1), cwRoutedGenerator P (E 2)} : Set (FundamentalGroup X x)) =
      ⊤ := by
  classical
  have hOne := cwRoutedGenerator_eq_one_of_right P (E 0) hTree
  let A : Subgroup (FundamentalGroup X x) :=
    Subgroup.closure {cwRoutedGenerator P (E 1), cwRoutedGenerator P (E 2)}
  apply le_antisymm le_top
  rw [← cwRoutedGenerator_closure P hhigh]
  apply (Subgroup.closure_le A).mpr
  rintro _ ⟨e,rfl⟩
  obtain ⟨j,rfl⟩ := E.surjective e
  fin_cases j
  · have h : cwRoutedGenerator P (E 0) ∈ A := hOne.symm ▸ A.one_mem
    exact h
  · exact Subgroup.subset_closure (Or.inl rfl)
  · exact Subgroup.subset_closure (Or.inr rfl)

include hhigh in
/-- The same two based edge loops generate the literal monodromy range of
any cover. This preserves their identities through the monodromy map. -/
theorem cwRoutedGenerator_three_edges_range
    {G : Type*} [Group G] (f : FundamentalGroup X x →* G)
    (E : Fin 3 ≃ Edge (X := X)) (P : ∀ v : Vertex (X := X), Path x (vertexPoint v))
    (hTree : P (rightVertex (E 0)) =
      (P (leftVertex (E 0))).trans (orientedEdgePath (E 0))) :
    Subgroup.closure
      ({f (cwRoutedGenerator P (E 1)), f (cwRoutedGenerator P (E 2))} : Set G) = f.range := by
  rw [← image_pair,← MonoidHom.map_closure,
    cwRoutedGenerator_closure_three_edges_omit hhigh E P hTree,Subgroup.map_top]

end WP.Topology.FiniteGraphPI1
