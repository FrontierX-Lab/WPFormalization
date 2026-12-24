import Papers.WP.Proof.Geometry.ActualNearestOrbitSites

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.CyclicBoundary

namespace WP.Geometry.HyperbolicDirichlet

/-- An original distance form nonpositive at both endpoints and zero in their true open
segment vanishes at both endpoints. -/
theorem distanceForm_zero_endpoints_of_openSegment (o q : ℍ) (a b w : ℂ)
    (hw : w ∈ openSegment ℝ a b) (ha : kleinDistanceForm o q a ≤ 0)
    (hb : kleinDistanceForm o q b ≤ 0) (hz : kleinDistanceForm o q w = 0) :
    kleinDistanceForm o q a = 0 ∧ kleinDistanceForm o q b = 0 := by
  obtain ⟨s, t, hs, ht, hst, he⟩ := hw
  have hh := kleinDistanceForm_combo o q a b s t hst
  rw [he, hz] at hh
  have hsa : 0 ≤ s * kleinDistanceForm o q a := by
    have htb := mul_nonpos_of_nonneg_of_nonpos ht.le hb
    linarith
  have htb : 0 ≤ t * kleinDistanceForm o q b := by
    have hsa' := mul_nonpos_of_nonneg_of_nonpos hs.le ha
    linarith
  exact ⟨le_antisymm ha ((mul_nonneg_iff_of_pos_left hs).mp hsa),
    le_antisymm hb ((mul_nonneg_iff_of_pos_left ht).mp htb)⟩

/-- Inside one actual open cyclic edge, every nonunit tied original orbit site is that
edge's unique true label. This is deduced from the original bisector rigidity. -/
theorem nonunit_tie_on_open_edge_eq_label (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (z : ℍ)
    (hz : klein z ∈ openSegment ℝ (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)))
    (γ : Γ) (hγ : γ ≠ 1) (htie : dist z o = dist z (γ • o)) :
    γ = actualEdgeLabel Γ hf o F hD i := by
  let a := orderedDirichletVertex Γ o F hD i
  let b := orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)
  let δ := actualEdgeLabel Γ hf o F hD i
  have hga : kleinDistanceForm o (γ • o) a = 0 ∧ kleinDistanceForm o (γ • o) b = 0 :=
    distanceForm_zero_endpoints_of_openSegment o (γ • o) a b (klein z) hz
      (deck_comparison_nonpos_on_full Γ hf o F hD γ a
        (orderedDirichletVertex_mem_extremePoints Γ o F hD i).1)
      (deck_comparison_nonpos_on_full Γ hf o F hD γ b
        (orderedDirichletVertex_mem_extremePoints Γ o F hD
          (finRotate (dirichletVertices Γ o F).card i)).1)
      ((dist_eq_iff_kleinDistanceForm_zero o (γ • o) z).mp htie)
  have hda : kleinDistanceForm o (δ • o) a = 0 := by
    have hh : a ∈ closedDirichletContact Γ o F δ := by
      rw [actualEdgeLabel_contact]
      exact left_mem_segment ℝ _ _
    exact hh.2
  have hdb : kleinDistanceForm o (δ • o) b = 0 := by
    have hh : b ∈ closedDirichletContact Γ o F δ := by
      rw [actualEdgeLabel_contact]
      exact right_mem_segment ℝ _ _
    exact hh.2
  have hqo : γ • o ≠ o := fun hh => hγ (IsCancelSMul.eq_one_of_smul hh)
  have hgc : kleinDistanceForm o (γ • o) (klein o) ≠ 0 := by
    have hp := kleinDistanceForm_at_site_pos (γ • o) o (Ne.symm hqo)
    rw [kleinDistanceForm_swap]
    linarith
  have hdc := cyclic_contact_center_ne_zero Γ hf o F hD i δ (actualEdgeLabel_contact Γ hf o F hD i)
  obtain ⟨t, ht, he⟩ := affine_zero_pair_proportional
    (kleinComparisonAffine o (γ • o)) (kleinComparisonAffine o (δ • o)) (klein o) a b
    (ordered_vertex_ne_center Γ o F hD i)
    (cyclic_neighbour_ratio_im_pos Γ hf o F hD i).ne' hga.1 hga.2 hda hdb hgc hdc
  have hs := kleinDistanceForm_site_rigidity o (γ • o) (δ • o) t ht hqo he
  exact IsCancelSMul.right_cancel γ δ o hs

/-- At a nonvertex of the original cell, two nonunit nearest original sites coincide.
The complete true boundary cover supplies the actual open edge when any tie exists. -/
theorem nonvertex_two_nonunit_ties_eq (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hvertex : klein z ∉ dirichletVertices Γ o F)
    (γ δ : Γ) (hγ : γ ≠ 1) (hδ : δ ≠ 1)
    (htγ : dist z o = dist z (γ • o)) (htδ : dist z o = dist z (δ • o)) : γ = δ := by
  have himg : klein z ∈ klein '' dirichletCell Γ o := ⟨z, hz, rfl⟩
  rw [klein_image_cell_full Γ o F hD] at himg
  have hzero := (dist_eq_iff_kleinDistanceForm_zero o (γ • o) z).mp htγ
  have hlin := contact_comparison_effective Γ o γ hγ (klein z) hzero
  have hfront := supporting_zero_mem_frontier (fullKleinPolyhedron Γ o F)
    (kleinComparisonAffine o (γ • o)) hlin (deck_comparison_nonpos_on_full Γ hf o F hD γ)
    himg.2 hzero
  rw [frontier_eq_cyclic_neighbour_chords Γ hf o F hD] at hfront
  obtain ⟨i, hi⟩ := mem_iUnion.mp hfront
  rw [← insert_endpoints_openSegment] at hi
  rcases hi with hi | hi | hi
  · exfalso
    apply hvertex
    rw [hi]
    exact (dirichletVertexEnumeration Γ o F hD i).2
  · exfalso
    apply hvertex
    rw [hi]
    exact (dirichletVertexEnumeration Γ o F hD
      (finRotate (dirichletVertices Γ o F).card i)).2
  · exact (nonunit_tie_on_open_edge_eq_label Γ hf o F hD i z hi γ hγ htγ).trans
      (nonunit_tie_on_open_edge_eq_label Γ hf o F hD i z hi δ hδ htδ).symm

end WP.Geometry.HyperbolicDirichlet
