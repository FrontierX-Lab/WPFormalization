import Papers.WP.Proof.Geometry.ActualFacetEndpointImages

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicDirichlet

/-- The genuine oriented affine line functional through an ordered endpoint pair. -/
def orientedFacetAffine (a b : ℂ) : ℂ →ᴬ[ℝ] ℝ :=
  (crossCLM (b - a)).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ ℂ (crossCLM (b - a) a)

theorem orientedFacetAffine_apply (a b w : ℂ) : orientedFacetAffine a b w = orient a b w := by
  change crossCLM (b - a) w - crossCLM (b - a) a = cross (b - a) (w - a)
  rw [← map_sub, crossCLM_apply]

/-- A different original site lies strictly on its own positive distance-comparison side. -/
theorem kleinDistanceForm_at_site_pos (o q : ℍ) (hq : q ≠ o) :
    0 < kleinDistanceForm o q (klein q) := by
  apply lt_of_not_ge
  intro hn
  have hh := (dist_le_iff_klein_halfplane o q q).mpr hn
  rw [dist_self] at hh
  exact (not_le_of_gt (dist_pos.mpr hq)) hh

/-- The distance comparison and actual cyclic orientation have opposite signs. Both
functionals are derived from the same actual facet and its true interior center. -/
theorem actual_cyclic_comparison_orientation (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (γ : Γ)
    (hγ : closedDirichletContact Γ o F γ = actualCyclicEdge Γ o F hD i) :
    ∃ t : ℝ, t < 0 ∧ ∀ w : ℂ,
      orient (orderedDirichletVertex Γ o F hD i)
        (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) w =
          t * kleinDistanceForm o (γ • o) w := by
  let a := orderedDirichletVertex Γ o F hD i
  let b := orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)
  have hga : kleinDistanceForm o (γ • o) a = 0 := by
    have hh : a ∈ closedDirichletContact Γ o F γ := by rw [hγ]; exact left_mem_segment ℝ _ _
    exact hh.2
  have hgb : kleinDistanceForm o (γ • o) b = 0 := by
    have hh : b ∈ closedDirichletContact Γ o F γ := by rw [hγ]; exact right_mem_segment ℝ _ _
    exact hh.2
  have hfc : 0 < orientedFacetAffine a b (klein o) := by
    rw [orientedFacetAffine_apply]
    exact actual_cyclic_edge_center_orientation Γ hf o F hD i
  have hgc : kleinDistanceForm o (γ • o) (klein o) < 0 := by
    have hle := deck_comparison_nonpos_on_full Γ hf o F hD γ (klein o)
      (interior_subset (klein_center_interior_full Γ o F hD))
    exact hle.lt_or_eq.resolve_right (cyclic_contact_center_ne_zero Γ hf o F hD i γ hγ)
  have hfa : orientedFacetAffine a b a = 0 := by rw [orientedFacetAffine_apply, orient_self_left]
  have hfb : orientedFacetAffine a b b = 0 := by rw [orientedFacetAffine_apply, orient_self_right]
  obtain ⟨t, _, he⟩ := affine_zero_pair_proportional (orientedFacetAffine a b)
    (kleinComparisonAffine o (γ • o)) (klein o) a b (ordered_vertex_ne_center Γ o F hD i)
    (cyclic_neighbour_ratio_im_pos Γ hf o F hD i).ne' hfa hfb hga hgb hfc.ne' hgc.ne
  have ht : t < 0 := by
    by_contra hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hn) hgc.le
    have hc := he (klein o)
    rw [kleinComparisonAffine_apply] at hc
    rw [← hc] at hh
    exact (not_le_of_gt hfc) hh
  refine ⟨t, ht, ?_⟩
  intro w
  simpa only [orientedFacetAffine_apply, kleinComparisonAffine_apply] using he w

/-- The original other orbit site is strictly on the right of its positively cyclic
Dirichlet facet. This is an actual metric fact, not an input orientation convention. -/
theorem actual_edge_label_site_orientation_neg (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    orient (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))
      (klein (actualEdgeLabel Γ hf o F hD i • o)) < 0 := by
  let γ := actualEdgeLabel Γ hf o F hD i
  have hq : γ • o ≠ o := by
    intro hh
    exact actualEdgeLabel_ne_one Γ hf o F hD i (IsCancelSMul.eq_one_of_smul hh)
  obtain ⟨t, ht, he⟩ := actual_cyclic_comparison_orientation Γ hf o F hD i γ
    (actualEdgeLabel_contact Γ hf o F hD i)
  rw [he]
  exact mul_neg_of_neg_of_pos ht (kleinDistanceForm_at_site_pos o (γ • o) hq)

end WP.Geometry.HyperbolicDirichlet
