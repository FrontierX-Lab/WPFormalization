import Papers.WP.Proof.Geometry.ActualNonvertexNearestSites

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

/-- The two actual adjacent facet labels and the identity give three distinct incident
original elements at every finite original polygon vertex. -/
theorem finite_vertex_three_incident_tiles (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F) :
    3 ≤ (incidentTiles Γ o z).card := by
  classical
  have hrange : klein z ∈ Set.range (orderedDirichletVertex Γ o F hD) := by
    rw [orderedDirichletVertex_range]
    exact hv
  obtain ⟨i, hi⟩ := hrange
  let prev := (finRotate (dirichletVertices Γ o F).card).symm i
  have hn : finRotate (dirichletVertices Γ o F).card prev = i := Equiv.apply_symm_apply _ _
  have hine : i ≠ prev := by
    intro he
    have hh := orderedDirichletVertex_adjacent_ne Γ hf o F hD prev
    apply hh
    rw [hn, he]
  have hci : klein z ∈ closedDirichletContact Γ o F (actualEdgeLabel Γ hf o F hD i) := by
    rw [actualEdgeLabel_contact, ← hi]
    exact left_mem_segment ℝ _ _
  have hcp : klein z ∈ closedDirichletContact Γ o F (actualEdgeLabel Γ hf o F hD prev) := by
    have hp : orderedDirichletVertex Γ o F hD
        (finRotate (dirichletVertices Γ o F).card prev) = klein z := by rw [hn]; exact hi
    rw [actualEdgeLabel_contact, ← hp]
    exact right_mem_segment ℝ _ _
  have h1 : (1 : Γ) ∈ incidentTiles Γ o z := by
    rw [mem_incidentTiles, dirichletTile, one_smul]
    exact hz
  have hmi : actualEdgeLabel Γ hf o F hD i ∈ incidentTiles Γ o z :=
    (mem_incidentTiles_iff_distance_eq Γ o z hz _).mpr
      ((dist_eq_iff_kleinDistanceForm_zero o _ z).mpr hci.2)
  have hmp : actualEdgeLabel Γ hf o F hD prev ∈ incidentTiles Γ o z :=
    (mem_incidentTiles_iff_distance_eq Γ o z hz _).mpr
      ((dist_eq_iff_kleinDistanceForm_zero o _ z).mpr hcp.2)
  have hne : actualEdgeLabel Γ hf o F hD i ≠ actualEdgeLabel Γ hf o F hD prev :=
    fun hh => hine (actualEdgeLabel_injective Γ hf o F hD hh)
  have hc : 2 < (incidentTiles Γ o z).card := Finset.two_lt_card_iff.mpr
    ⟨1, actualEdgeLabel Γ hf o F hD i, actualEdgeLabel Γ hf o F hD prev,
      h1, hmi, hmp, Ne.symm (actualEdgeLabel_ne_one Γ hf o F hD i),
      Ne.symm (actualEdgeLabel_ne_one Γ hf o F hD prev), hne⟩
  omega

/-- A finite actual cell point is a true full-polygon vertex exactly when at least three
original tiles meet there. Nonvertices cannot have two distinct nonunit ties. -/
theorem finite_vertex_iff_three_incident_tiles (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) :
    klein z ∈ dirichletVertices Γ o F ↔ 3 ≤ (incidentTiles Γ o z).card := by
  classical
  constructor
  · exact finite_vertex_three_incident_tiles Γ hf o F hD z hz
  · intro hc
    by_contra hv
    have h1 : (1 : Γ) ∈ incidentTiles Γ o z := by
      rw [mem_incidentTiles, dirichletTile, one_smul]
      exact hz
    have he : 1 < ((incidentTiles Γ o z).erase 1).card := by
      rw [Finset.card_erase_of_mem h1]
      omega
    obtain ⟨γ, δ, hγ, hδ, hne⟩ := Finset.one_lt_card_iff.mp he
    obtain ⟨hγ1, hγmem⟩ := Finset.mem_erase.mp hγ
    obtain ⟨hδ1, hδmem⟩ := Finset.mem_erase.mp hδ
    exact hne (nonvertex_two_nonunit_ties_eq Γ hf o F hD z hz hv γ δ hγ1 hδ1
      ((mem_incidentTiles_iff_distance_eq Γ o z hz γ).mp hγmem)
      ((mem_incidentTiles_iff_distance_eq Γ o z hz δ).mp hδmem))

/-- The nearest sites are genuine distinct H2 orbit points, not merely formal edge labels. -/
theorem finite_vertex_iff_three_nearest_sites (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) :
    klein z ∈ dirichletVertices Γ o F ↔ 3 ≤ (nearestOrbitSites Γ o z).card := by
  rw [nearestOrbitSites_card]
  exact finite_vertex_iff_three_incident_tiles Γ hf o F hD z hz

theorem nonvertex_nearest_sites_card_le_two (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∉ dirichletVertices Γ o F) :
    (nearestOrbitSites Γ o z).card ≤ 2 := by
  have hn : ¬ 3 ≤ (nearestOrbitSites Γ o z).card :=
    fun hh => hv ((finite_vertex_iff_three_nearest_sites Γ hf o F hD z hz).mpr hh)
  omega

end WP.Geometry.HyperbolicDirichlet
