import Papers.WP.Proof.Topology.FiniteGraph.CWEdges
import Papers.WP.Proof.External.ShortFundamentalGroupGeometry
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.TotallyDisconnected

noncomputable section
open Set Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]

lemma vertexPoint_surjective_of_no_positive_cells
    (hcell : ∀ n : ℕ, 1 ≤ n → IsEmpty (cell (univ : Set X) n)) :
    Function.Surjective (vertexPoint (X := X)) := by
  intro x
  have hx : x ∈ ⋃ (n : ℕ) (e : cell (univ : Set X) n), closedCell n e := by
    rw [CWComplex.union]
    trivial
  obtain ⟨n,e,he⟩ := by simpa only [mem_iUnion] using hx
  cases n with
  | zero =>
    rw [closedCell_zero_eq_singleton] at he
    exact ⟨e,he.symm⟩
  | succ n => exact ((hcell (n+1) (by omega)).false e).elim

lemma subsingleton_of_no_edges [T2Space X] [CWComplex.Finite (univ : Set X)]
    [PreconnectedSpace X]
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))
    (hedge : IsEmpty (Edge (X := X))) : Subsingleton X := by
  have hcell : ∀ n : ℕ, 1 ≤ n → IsEmpty (cell (univ : Set X) n) := by
    intro n hn
    rcases n with _ | _ | n
    · omega
    · exact hedge
    · exact hhigh _ (by omega)
  letI : _root_.Finite (Vertex (X := X)) := CWComplex.FiniteType.finite_cell 0
  letI : _root_.Finite X := Finite.of_surjective vertexPoint
    (vertexPoint_surjective_of_no_positive_cells hcell)
  exact subsingleton_of_preconnected_totallyDisconnected

/-- The exact generator conclusion in the original zero-edge case.
This is a base case for the one-dimensional theorem, not its full realization. -/
theorem generators_of_no_edges [T2Space X] [CWComplex.Finite (univ : Set X)]
    [PreconnectedSpace X]
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))
    (hedge : IsEmpty (Edge (X := X))) (x : X) :
    ∃ s : Finset (FundamentalGroup X x),
      Subgroup.closure (s : Set (FundamentalGroup X x)) = ⊤ ∧
      s.card ≤ Nat.card (Edge (X := X)) := by
  letI := subsingleton_of_no_edges hhigh hedge
  letI : Nonempty X := ⟨x⟩
  haveI : Subsingleton (FundamentalGroup X x) := inferInstance
  refine ⟨∅,?_,by simp⟩
  apply top_unique
  intro g hg
  rw [Subsingleton.elim g 1]
  exact Subgroup.one_mem _

end WP.Topology.FiniteGraphPI1
