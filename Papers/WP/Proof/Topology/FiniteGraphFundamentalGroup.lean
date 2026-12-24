import Papers.WP.Proof.Topology.FiniteGraph.CWEdgeGeneration
import Papers.WP.Proof.External.ShortFundamentalGroupGeometry

noncomputable section
open Set Metric Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1
variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]

/-- The actual vertex stars and open edge interiors form a cover of the
original one-dimensional CW space. -/
def graphCover : Vertex (X := X) ⊕ Edge (X := X) → Set X :=
  Sum.elim vertexStar (openCell 1)

lemma graphCover_isOpen [CWComplex.Finite (univ : Set X)]
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n))
    (i : Vertex (X := X) ⊕ Edge (X := X)) : IsOpen (graphCover i) := by
  cases i with
  | inl v => exact isOpen_vertexStar v
  | inr e => exact isOpen_maximal_openCell 1 e (fun n hn => hhigh n (by omega))

lemma graphCover_covers
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n)) :
    ⋃ i, graphCover (X := X) i = univ := by
  apply iUnion_eq_univ_iff.mpr
  intro x
  rcases exists_vertex_or_halfEdge hhigh x with ⟨v,rfl⟩ | ⟨e,b,t,rfl⟩
  · exact ⟨.inl v,vertexPoint_mem_star v⟩
  · by_cases ht : t = 0
    · subst t
      exact ⟨.inl (armVertex e b),by simpa only [armMap_zero,graphCover,Sum.elim_inl] using vertexPoint_mem_star (armVertex e b)⟩
    · exact ⟨.inr e,armMap_mem_openCell_of_pos e b t (lt_of_le_of_ne t.property.1 (Ne.symm ht))⟩

/-- The explicit edge loops generate the genuine topological fundamental group
of a finite connected one-dimensional CW complex. -/
theorem candidateGenerators_closure [CWComplex.Finite (univ : Set X)] [PreconnectedSpace X]
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n)) (x : X) :
    Subgroup.closure (candidateGenerators x : Set (FundamentalGroup X x)) = ⊤ := by
  apply LocalPathGeneration.subgroup_eq_top_of_open_cover graphCover
    (graphCover_isOpen hhigh) (graphCover_covers hhigh) (geometricSpokes hhigh x)
  intro i a b γ hγ
  cases i with
  | inl v =>
    rw [geometricSpokes_close_star hhigh x v γ hγ]
    exact Subgroup.one_mem _
  | inr e => exact geometricSpokes_close_edge_mem hhigh x e γ hγ

/-- Exactly the registered finite-graph theorem, for the original topological CW
object and its actual fundamental group. No external classical input remains. -/
theorem generators [CWComplex.Finite (univ : Set X)] [PreconnectedSpace X]
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n)) (x : X) :
    ∃ s : Finset (FundamentalGroup X x),
      Subgroup.closure (s : Set (FundamentalGroup X x)) = ⊤ ∧
      s.card ≤ Nat.card (cell (univ : Set X) 1) :=
  ⟨candidateGenerators x,candidateGenerators_closure hhigh x,candidateGenerators_card_le x⟩

def classics : WP.External.ShortFundamentalGroupGeometry.FiniteGraphFundamentalGroupClassics where
  generators := by
    intro X _ _ K hf hhigh hp x
    letI := K
    letI := hf
    letI := hp
    exact generators hhigh x

end WP.Topology.FiniteGraphPI1
