import Papers.WP.Proof.Geometry.ClosedDiskKleinOrientation

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicDirichlet

theorem orient_center_ratio (c a b : ℂ) (ha : a - c ≠ 0) :
    orient a b c = Complex.normSq (a - c) * ((b - c) / (a - c)).im := by
  have hn : Complex.normSq (a - c) ≠ 0 := (Complex.normSq_pos.mpr ha).ne'
  simp only [orient, cross, Complex.sub_re, Complex.sub_im, Complex.div_im]
  field_simp
  ring

/-- The same actual cyclic facet has its original interior center strictly on the left,
including the wrap-around edge and facets with ideal endpoints. -/
theorem actual_cyclic_edge_center_orientation (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    0 < orient (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) (klein o) := by
  have ha := ordered_vertex_ne_center Γ o F hD i
  rw [orient_center_ratio _ _ _ ha]
  exact mul_pos (Complex.normSq_pos.mpr ha) (cyclic_neighbour_ratio_im_pos Γ hf o F hD i)

/-- Both endpoints of the original finite cyclic facet are retained by the actual
inverse deck action as the two partner endpoints. The order is determined subsequently. -/
theorem actualEdgePartner_endpoints_unordered (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    let p := orderedDirichletVertex Γ o F hD
    let next := finRotate (dirichletVertices Γ o F).card
    let j := actualEdgePairing Γ hf o F hD i
    let g := Matrix.SpecialLinearGroup.mapGL ℝ (((actualEdgeLabel Γ hf o F hD i)⁻¹ : Γ) : SL(2, ℝ))
    (kleinAction g (p i) = p j ∧ kleinAction g (p (next i)) = p (next j)) ∨
      (kleinAction g (p i) = p (next j) ∧ kleinAction g (p (next i)) = p j) := by
  let p := orderedDirichletVertex Γ o F hD
  let next := finRotate (dirichletVertices Γ o F).card
  let j := actualEdgePairing Γ hf o F hD i
  let g := Matrix.SpecialLinearGroup.mapGL ℝ (((actualEdgeLabel Γ hf o F hD i)⁻¹ : Γ) : SL(2, ℝ))
  change (_ ∧ _) ∨ (_ ∧ _)
  have hnorm (k : Fin (dirichletVertices Γ o F).card) : ‖p k‖ ≤ 1 :=
    dirichletVertices_norm_le_one Γ hf o F hD _ (dirichletVertexEnumeration Γ o F hD k).2
  have hseg : segment ℝ (kleinAction g (p i)) (kleinAction g (p (next i))) =
      actualCyclicEdge Γ o F hD j := by
    rw [← kleinAction_image_segment_closed g _ _ (hnorm i) (hnorm (next i))]
    exact actualEdgePartner_whole_facet Γ hf o F hD i
  have himgA : kleinAction g (p i) ∈ fullKleinPolyhedron Γ o F := by
    have hh : kleinAction g (p i) ∈ actualCyclicEdge Γ o F hD j := by
      rw [← hseg]
      exact left_mem_segment ℝ _ _
    have hh' := cyclic_neighbour_chord_subset_frontier Γ hf o F hD j hh
    exact (isClosed_fullKleinPolyhedron Γ o F).frontier_subset hh'
  have himgB : kleinAction g (p (next i)) ∈ fullKleinPolyhedron Γ o F := by
    have hh : kleinAction g (p (next i)) ∈ actualCyclicEdge Γ o F hD j := by
      rw [← hseg]
      exact right_mem_segment ℝ _ _
    have hh' := cyclic_neighbour_chord_subset_frontier Γ hf o F hD j hh
    exact (isClosed_fullKleinPolyhedron Γ o F).frontier_subset hh'
  have hj := orderedDirichletVertex_mem_extremePoints Γ o F hD j
  have hjn := orderedDirichletVertex_mem_extremePoints Γ o F hD (next j)
  have hja : p j ∈ segment ℝ (kleinAction g (p i)) (kleinAction g (p (next i))) := by
    rw [hseg]
    exact left_mem_segment ℝ _ _
  have hjb : p (next j) ∈ segment ℝ (kleinAction g (p i)) (kleinAction g (p (next i))) := by
    rw [hseg]
    exact right_mem_segment ℝ _ _
  have hA := (mem_extremePoints_iff_forall_segment.mp hj).2 _ himgA _ himgB hja
  have hB := (mem_extremePoints_iff_forall_segment.mp hjn).2 _ himgA _ himgB hjb
  rcases hA with hA | hA
  · rcases hB with hB | hB
    · exact (orderedDirichletVertex_adjacent_ne Γ hf o F hD j (hA.symm.trans hB)).elim
    · exact Or.inl ⟨hA, hB⟩
  · rcases hB with hB | hB
    · exact Or.inr ⟨hB, hA⟩
    · exact (orderedDirichletVertex_adjacent_ne Γ hf o F hD j (hA.symm.trans hB)).elim

end WP.Geometry.HyperbolicDirichlet
