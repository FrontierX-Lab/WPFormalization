import Papers.WP.Proof.Geometry.KleinBisectorRigidity

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.CyclicBoundary

namespace WP.Geometry.HyperbolicDirichlet

/-- The unchanged actual closed cyclic facet, including ideal endpoints. -/
def actualCyclicEdge (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : Set ℂ :=
  segment ℝ (orderedDirichletVertex Γ o F hD i)
    (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))

/-- An original comparison realizing a true edge is strictly nonzero at the center. -/
theorem cyclic_contact_center_ne_zero (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (γ : Γ)
    (hγ : closedDirichletContact Γ o F γ = actualCyclicEdge Γ o F hD i) :
    kleinDistanceForm o (γ • o) (klein o) ≠ 0 := by
  intro hz
  have hc : klein o ∈ interior (fullKleinPolyhedron Γ o F) := klein_center_interior_full Γ o F hD
  have hm : klein o ∈ closedDirichletContact Γ o F γ := ⟨interior_subset hc, hz⟩
  rw [hγ] at hm
  have hb := cyclic_neighbour_chord_subset_frontier Γ hf o F hD i hm
  exact Set.disjoint_left.mp disjoint_interior_frontier hc hb

/-- A genuine cyclic facet has a unique original group label, even among elements outside F. -/
theorem actual_cyclic_contact_label_unique (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (γ δ : Γ)
    (hγ : closedDirichletContact Γ o F γ = actualCyclicEdge Γ o F hD i)
    (hδ : closedDirichletContact Γ o F δ = actualCyclicEdge Γ o F hD i) : γ = δ := by
  let a := orderedDirichletVertex Γ o F hD i
  let b := orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)
  have hga : kleinDistanceForm o (γ • o) a = 0 := by
    have hh : a ∈ closedDirichletContact Γ o F γ := by rw [hγ]; exact left_mem_segment ℝ _ _
    exact hh.2
  have hgb : kleinDistanceForm o (γ • o) b = 0 := by
    have hh : b ∈ closedDirichletContact Γ o F γ := by rw [hγ]; exact right_mem_segment ℝ _ _
    exact hh.2
  have hda : kleinDistanceForm o (δ • o) a = 0 := by
    have hh : a ∈ closedDirichletContact Γ o F δ := by rw [hδ]; exact left_mem_segment ℝ _ _
    exact hh.2
  have hdb : kleinDistanceForm o (δ • o) b = 0 := by
    have hh : b ∈ closedDirichletContact Γ o F δ := by rw [hδ]; exact right_mem_segment ℝ _ _
    exact hh.2
  have hgc := cyclic_contact_center_ne_zero Γ hf o F hD i γ hγ
  have hdc := cyclic_contact_center_ne_zero Γ hf o F hD i δ hδ
  obtain ⟨t, ht, he⟩ := affine_zero_pair_proportional
    (kleinComparisonAffine o (γ • o)) (kleinComparisonAffine o (δ • o)) (klein o) a b
    (ordered_vertex_ne_center Γ o F hD i)
    (cyclic_neighbour_ratio_im_pos Γ hf o F hD i).ne' hga hgb hda hdb hgc hdc
  have hqo : γ • o ≠ o := by
    intro hh
    apply hgc
    rw [hh]
    simp [kleinDistanceForm]
  have hsites : γ • o = δ • o := kleinDistanceForm_site_rigidity o (γ • o) (δ • o) t ht hqo he
  exact IsCancelSMul.right_cancel γ δ o hsites

/-- The actual cyclic edge indexing is injective.  Its orientation rules out swapping the
same endpoints, without deleting any unit-circle vertex. -/
theorem actualCyclicEdge_injective (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    Function.Injective (actualCyclicEdge Γ o F hD) := by
  intro i j he
  let p := orderedDirichletVertex Γ o F hD
  let next := finRotate (dirichletVertices Γ o F).card
  have hpa : p i ∈ segment ℝ (p j) (p (next j)) := by
    change p i ∈ actualCyclicEdge Γ o F hD j
    rw [← he]
    exact left_mem_segment ℝ _ _
  have hpb : p (next i) ∈ segment ℝ (p j) (p (next j)) := by
    change p (next i) ∈ actualCyclicEdge Γ o F hD j
    rw [← he]
    exact right_mem_segment ℝ _ _
  have hai := orderedDirichletVertex_mem_extremePoints Γ o F hD i
  have hbi := orderedDirichletVertex_mem_extremePoints Γ o F hD (next i)
  have haj := orderedDirichletVertex_mem_extremePoints Γ o F hD j
  have hbj := orderedDirichletVertex_mem_extremePoints Γ o F hD (next j)
  have ha := (mem_extremePoints_iff_forall_segment.mp hai).2 _ haj.1 _ hbj.1 hpa
  have hb := (mem_extremePoints_iff_forall_segment.mp hbi).2 _ haj.1 _ hbj.1 hpb
  rcases ha with ha | ha
  · exact orderedDirichletVertex_injective Γ o F hD ha.symm
  rcases hb with hb | hb
  · have hi := cyclic_neighbour_ratio_im_pos Γ hf o F hD i
    have hj := cyclic_neighbour_ratio_im_pos Γ hf o F hD j
    change 0 < ((p (next i) - klein o) / (p i - klein o)).im at hi
    change 0 < ((p (next j) - klein o) / (p j - klein o)).im at hj
    change p (next j) = p i at ha
    change p j = p (next i) at hb
    rw [ha, hb] at hj
    rw [← inv_div, Complex.inv_im] at hj
    have hn : -((p (next i) - klein o) / (p i - klein o)).im /
        Complex.normSq ((p (next i) - klein o) / (p i - klein o)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)
    exact (not_lt_of_ge hn hj).elim
  · exact (orderedDirichletVertex_adjacent_ne Γ hf o F hD i (ha.symm.trans hb)).elim

/-- The label is selected from the actual original finite defining set; existence and
uniqueness have already been proved for the actual contact, rather than supplied as data. -/
def actualEdgeLabel (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : Γ :=
  (Classical.choose (cyclic_edge_eq_original_contact Γ hf o F hD i) : F)

theorem actualEdgeLabel_mem (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : actualEdgeLabel Γ hf o F hD i ∈ F :=
  (Classical.choose (cyclic_edge_eq_original_contact Γ hf o F hD i)).2

theorem actualEdgeLabel_contact (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    closedDirichletContact Γ o F (actualEdgeLabel Γ hf o F hD i) = actualCyclicEdge Γ o F hD i :=
  (Classical.choose_spec (cyclic_edge_eq_original_contact Γ hf o F hD i)).2

theorem actualEdgeLabel_ne_one (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : actualEdgeLabel Γ hf o F hD i ≠ 1 := by
  intro hh
  have hn := cyclic_contact_center_ne_zero Γ hf o F hD i _ (actualEdgeLabel_contact Γ hf o F hD i)
  rw [hh, one_smul] at hn
  exact hn (by simp [kleinDistanceForm])

theorem actualEdgeLabel_unique (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (γ : Γ)
    (hγ : closedDirichletContact Γ o F γ = actualCyclicEdge Γ o F hD i) :
    γ = actualEdgeLabel Γ hf o F hD i :=
  actual_cyclic_contact_label_unique Γ hf o F hD i γ _ hγ (actualEdgeLabel_contact Γ hf o F hD i)

theorem actualEdgeLabel_injective (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    Function.Injective (actualEdgeLabel Γ hf o F hD) := by
  intro i j he
  apply actualCyclicEdge_injective Γ hf o F hD
  rw [← actualEdgeLabel_contact Γ hf o F hD i, he, actualEdgeLabel_contact]

end WP.Geometry.HyperbolicDirichlet
