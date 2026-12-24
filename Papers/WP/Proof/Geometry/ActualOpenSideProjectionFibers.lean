import Papers.WP.Proof.Geometry.ActualNamedRetainedPairing
import Papers.WP.Proof.Geometry.ActualIncidentVertexTransport

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

namespace WP.Geometry.HyperbolicDirichlet

/-- At a real original open-side point, EVERY original group element sending the point
back into D is the identity or that side's original inverse label. -/
theorem open_side_deck_to_cell_classification (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (z : ℍ)
    (hz : klein z ∈ openSegment ℝ (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)))
    (a : Γ) (ha : a • z ∈ dirichletCell Γ o) :
    a=1 ∨ a=(actualEdgeLabel Γ hf o F hD i)⁻¹ := by
  have hzD := mem_dirichletCell_of_cyclicSide Γ hf o F hD i z
    (openSegment_subset_segment _ _ _ hz)
  have hinc : a⁻¹ ∈ incidentTiles Γ o z := by
    rw [mem_incidentTiles, dirichletTile, mem_smul_set_iff_inv_smul_mem, inv_inv]
    exact ha
  by_cases hunit : a=1
  · exact Or.inl hunit
  · right
    have he := nonunit_tie_on_open_edge_eq_label Γ hf o F hD i z hz a⁻¹
      (inv_ne_one.mpr hunit) ((mem_incidentTiles_iff_distance_eq Γ o z hzD a⁻¹).mp hinc)
    simpa only [inv_inv] using congrArg Inv.inv he

/-- True quotient fibers on an original open side have only the two actual paired
points in the original D. This is an iff about the ACTUAL projection map. -/
theorem open_side_projection_eq_iff (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (z : ℍ)
    (hz : klein z ∈ openSegment ℝ (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)))
    (w : ℍ) (hw : w ∈ dirichletCell Γ o) :
    OrbitSurface.projection Γ z = OrbitSurface.projection Γ w ↔
      w=z ∨ w=(actualEdgeLabel Γ hf o F hD i)⁻¹ • z := by
  constructor
  · intro hp
    obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp hp
    have hclass := open_side_deck_to_cell_classification Γ hf o F hD i z hz a (ha ▸ hw)
    rcases hclass with rfl | he
    · exact Or.inl (by simpa only [one_smul] using ha.symm)
    · exact Or.inr (by simpa only [he] using ha.symm)
  · rintro (rfl | rfl)
    · rfl
    · exact (OrbitSurface.projection_smul Γ _ z).symm

/-- Freeness and the original nonunit side label make the two actual fiber points distinct. -/
theorem inverse_side_label_smul_ne (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (z : ℍ) :
    (actualEdgeLabel Γ hf o F hD i)⁻¹ • z ≠ z := by
  intro he
  exact (inv_ne_one.mpr (actualEdgeLabel_ne_one Γ hf o F hD i))
    (IsCancelSMul.eq_one_of_smul he)

/-- The FULL original-D fiber set is exactly the two-point set; no hidden tile list,
properness or endpoint assumption is passed as an input. -/
theorem open_side_projection_fiber (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (z : ℍ)
    (hz : klein z ∈ openSegment ℝ (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))) :
    {w : ℍ | w ∈ dirichletCell Γ o ∧ OrbitSurface.projection Γ w=OrbitSurface.projection Γ z} =
      {z, (actualEdgeLabel Γ hf o F hD i)⁻¹ • z} := by
  have hs : klein z ∈ actualCyclicEdge Γ o F hD i := openSegment_subset_segment _ _ _ hz
  have hD0 := mem_dirichletCell_of_cyclicSide Γ hf o F hD i z hs
  have hD1 := mem_dirichletCell_of_cyclicSide Γ hf o F hD _ _
    (cyclicSide_inverse_label_mem Γ hf o F hD i z hs)
  ext w
  constructor
  · rintro ⟨hw, hp⟩
    exact (mem_insert_iff.mpr <| (open_side_projection_eq_iff Γ hf o F hD i z hz w hw).mp
      hp.symm |>.imp_right mem_singleton_iff.mpr)
  · intro hw
    rcases mem_insert_iff.mp hw with rfl | hw
    · exact ⟨hD0, rfl⟩
    · have he := mem_singleton_iff.mp hw
      subst w
      exact ⟨hD1, OrbitSurface.projection_smul Γ _ z⟩

/-- A real original OPEN side point is not any original polygon vertex, deduced from
actual extreme-point geometry rather than a new classification assumption. -/
theorem open_side_not_original_vertex (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (z : ℍ)
    (hz : klein z ∈ openSegment ℝ (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))) :
    klein z ∉ dirichletVertices Γ o F := by
  intro hv
  have he := (mem_extremePoints.mp ((mem_dirichletVertices_iff Γ o F (klein z)).mp hv)).2
    _ (orderedDirichletVertex_mem_extremePoints Γ o F hD i).1
    _ (orderedDirichletVertex_mem_extremePoints Γ o F hD
      (finRotate (dirichletVertices Γ o F).card i)).1 hz
  exact orderedDirichletVertex_adjacent_ne Γ hf o F hD i (he.1.trans he.2.symm)

/-- Finite original vertices and original open-edge cutpoints have DISJOINT actual
quotient projections, from true incident-corner preservation and actual open-side geometry. -/
theorem finite_vertex_projection_ne_open_side (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (v : ℍ) (hvD : v ∈ dirichletCell Γ o) (hv : klein v ∈ dirichletVertices Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (z : ℍ)
    (hz : klein z ∈ openSegment ℝ (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))) :
    OrbitSurface.projection Γ v ≠ OrbitSurface.projection Γ z := by
  intro hp
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ v z).mp hp
  have hzD := mem_dirichletCell_of_cyclicSide Γ hf o F hD i z
    (openSegment_subset_segment _ _ _ hz)
  have hinc : a⁻¹ ∈ incidentTiles Γ o v := by
    rw [mem_incidentTiles, dirichletTile, mem_smul_set_iff_inv_smul_mem, inv_inv, ha]
    exact hzD
  have hw := (incident_inverse_is_finite_vertex Γ hf o F hD v hvD hv a⁻¹ hinc).2
  simp only [inv_inv, ha] at hw
  exact open_side_not_original_vertex Γ hf o F hD i z hz hw

end WP.Geometry.HyperbolicDirichlet
