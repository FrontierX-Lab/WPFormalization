import Papers.WP.Proof.Coefficients.V5ClassifiedCoefficient.Enumeration

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.ClassifiedCoefficient
open WP.External WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundaryGraph
open scoped BigOperators

/-- The actual source classified numerator is EXACTLY the finite actual WP
allocation series to which the proved parent coefficient theorem applies. -/
theorem joined_series_identification (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b w N : ℕ) (q : Fin b → ℕ) (p : Fin w → ℕ)
    (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ) :
    allocatedBoundarySeries P G (joinedDegrees q p) (joinedLengths q p Lc Ls)
        (joinedAllocations b w N p) = classifiedGraphSeries P G b w N q p Lc Ls := by
  unfold allocatedBoundarySeries joinedAllocations classifiedGraphSeries
  rw [Finset.sum_image (fun a _ c _ h => joinedGenus_injective b w N h)]
  rw [stable_boundary_series_literal,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact joined_vertex_product P G b w N q p Lc Ls a

lemma joined_value_identification (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b w N : ℕ) (q : Fin b → ℕ) (p : Fin w → ℕ)
    (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ) (x : ℝ) :
    allocatedBoundaryValue P G (joinedDegrees q p) (joinedLengths q p Lc Ls)
        (joinedAllocations b w N p) x = classifiedGraphValue P G b w N q p Lc Ls x := by
  unfold allocatedBoundaryValue classifiedGraphValue
  rw [joined_series_identification]

lemma classified_graph_series_zero_no_stable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b N : ℕ) (hN : 0 < N) (q : Fin b → ℕ) (p : Fin 0 → ℕ)
    (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ) :
    classifiedGraphSeries P G b 0 N q p Lc Ls = 0 := by
  rw [classifiedGraphSeries,stable_boundary_series_literal,zero_stable_allocations N hN p]
  simp only [Finset.sum_empty,mul_zero]

lemma classified_graph_value_zero_no_stable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b N : ℕ) (hN : 0 < N) (q : Fin b → ℕ) (p : Fin 0 → ℕ)
    (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ) (x : ℝ) :
    classifiedGraphValue P G b 0 N q p Lc Ls x = 0 := by
  unfold classifiedGraphValue
  rw [classified_graph_series_zero_no_stable P G b N hN q p Lc Ls]
  simp

end WP.V5.Stage1.ClassifiedCoefficient
