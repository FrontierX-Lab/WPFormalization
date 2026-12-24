import Papers.WP.Proof.Geometry.PlanarCornerConeGerms
import Papers.WP.Proof.Geometry.ActualOrderedSidePairing

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.EuclideanConvexFan WP.Geometry.CircularSectors WP.Geometry.CenterFans
open WP.Geometry.CornerCones

namespace WP.Geometry.HyperbolicDirichlet

/-- The actual translated Euclidean cone spanned by the previous and next original vertices. -/
def dirichletVertexCone (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : Set ℂ :=
  {x | x - orderedDirichletVertex Γ o F hD i ∈ positiveCone
    (orderedDirichletVertex Γ o F hD ((finRotate (dirichletVertices Γ o F).card).symm i) -
      orderedDirichletVertex Γ o F hD i)
    (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i) -
      orderedDirichletVertex Γ o F hD i)}

theorem actual_vertex_neighbor_indices_distinct (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    (finRotate (dirichletVertices Γ o F).card).symm i ≠ i ∧
    (finRotate (dirichletVertices Γ o F).card).symm i ≠
      finRotate (dirichletVertices Γ o F).card i := by
  let p := orderedDirichletVertex Γ o F hD
  let next := finRotate (dirichletVertices Γ o F).card
  let prev := next.symm i
  have hn : next prev = i := next.apply_symm_apply i
  have hpi : prev ≠ i := by
    intro he
    have hh := orderedDirichletVertex_adjacent_ne Γ hf o F hD prev
    apply hh
    rw [hn, he]
  refine ⟨hpi, ?_⟩
  intro he
  change prev = next i at he
  have hedge : actualCyclicEdge Γ o F hD prev = actualCyclicEdge Γ o F hD i := by
    change segment ℝ (p prev) (p (next prev)) = segment ℝ (p i) (p (next i))
    rw [hn, he]
    exact segment_symm ℝ _ _
  exact hpi (actualCyclicEdge_injective Γ hf o F hD hedge)

/-- The whole actual PF lies on the correct side of each original cyclic support. -/
theorem actual_cyclic_support_orientation_nonneg (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (x : ℂ) (hx : x ∈ fullKleinPolyhedron Γ o F) :
    0 ≤ orient (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) x := by
  obtain ⟨t, ht, he⟩ := actual_cyclic_comparison_orientation Γ hf o F hD i
    (actualEdgeLabel Γ hf o F hD i) (actualEdgeLabel_contact Γ hf o F hD i)
  rw [he]
  exact mul_nonneg_of_nonpos_of_nonpos ht.le (deck_comparison_nonpos_on_full Γ hf o F hD _ x hx)

/-- The two true neighbor directions are independent, with the orientation dictated by
the original positive cyclic boundary. Endpoints of norm one remain allowed. -/
theorem actual_corner_cross_pos (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    0 < cross
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i) -
        orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD ((finRotate (dirichletVertices Γ o F).card).symm i) -
        orderedDirichletVertex Γ o F hD i) := by
  let p := orderedDirichletVertex Γ o F hD
  let next := finRotate (dirichletVertices Γ o F).card
  let prev := next.symm i
  let γ := actualEdgeLabel Γ hf o F hD i
  have hprev := orderedDirichletVertex_mem_extremePoints Γ o F hD prev
  have hi := orderedDirichletVertex_mem_extremePoints Γ o F hD i
  have hn := orderedDirichletVertex_mem_extremePoints Γ o F hD (next i)
  have hdist := actual_vertex_neighbor_indices_distinct Γ hf o F hD i
  have hle := deck_comparison_nonpos_on_full Γ hf o F hD γ (p prev) hprev.1
  have hne : kleinDistanceForm o (γ • o) (p prev) ≠ 0 := by
    intro hz
    have hm : p prev ∈ closedDirichletContact Γ o F γ := ⟨hprev.1, hz⟩
    rw [actualEdgeLabel_contact] at hm
    have he := (mem_extremePoints_iff_forall_segment.mp hprev).2 _ hi.1 _ hn.1 hm
    rcases he with he | he
    · exact hdist.1 (orderedDirichletVertex_injective Γ o F hD he).symm
    · exact hdist.2 (orderedDirichletVertex_injective Γ o F hD he).symm
  have hneg := hle.lt_or_eq.resolve_right hne
  obtain ⟨t, ht, he⟩ := actual_cyclic_comparison_orientation Γ hf o F hD i γ
    (actualEdgeLabel_contact Γ hf o F hD i)
  change 0 < orient (p i) (p (next i)) (p prev)
  rw [he]
  exact mul_pos_of_neg_of_neg ht hneg

/-- The two genuine incident supporting inequalities constrain the entire actual PF to
the actual neighbor cone. This is proved, rather than a local-cone interface field. -/
theorem full_polyhedron_subset_vertex_cone (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    fullKleinPolyhedron Γ o F ⊆ dirichletVertexCone Γ o F hD i := by
  let p := orderedDirichletVertex Γ o F hD
  let next := finRotate (dirichletVertices Γ o F).card
  let prev := next.symm i
  have hn : next prev = i := next.apply_symm_apply i
  intro x hx
  have hleft := actual_cyclic_support_orientation_nonneg Γ hf o F hD i x hx
  have hright := actual_cyclic_support_orientation_nonneg Γ hf o F hD prev x hx
  change 0 ≤ orient (p prev) (p (next prev)) x at hright
  rw [hn, orient_cyclic (p prev) (p i) x] at hright
  have hcone := mem_positiveCone_of_cross_nonneg (p (next i) - p i) (p prev - p i)
    (x - p i) (actual_corner_cross_pos Γ hf o F hD i) hleft hright
  rw [positiveCone_comm] at hcone
  exact hcone

theorem neighbor_triangle_subset_full_polyhedron (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    centerTriangle (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD ((finRotate (dirichletVertices Γ o F).card).symm i))
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) ⊆
        fullKleinPolyhedron Γ o F := by
  apply convexHull_min ?_ (convex_fullKleinPolyhedron Γ o F)
  intro x hx
  rcases hx with rfl | rfl | rfl
  · exact (orderedDirichletVertex_mem_extremePoints Γ o F hD i).1
  · exact (orderedDirichletVertex_mem_extremePoints Γ o F hD _).1
  · exact (orderedDirichletVertex_mem_extremePoints Γ o F hD _).1

end WP.Geometry.HyperbolicDirichlet
