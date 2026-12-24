import Papers.WP.Proof.Geometry.ActualFiniteCornerGerm
import Papers.WP.Proof.Geometry.ActualIncidentVertexTransport

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

/-- The true incident tile germ is pulled back from its actual finite inverse vertex cone.
Only continuity of the original action and Klein map is used; no angle identification is assumed. -/
theorem exists_incident_tile_corner_radius (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ : incidentTiles Γ o z) : ∃ r : ℝ, 0 < r ∧ ∀ w ∈ ball z r,
      w ∈ dirichletTile Γ o (γ : Γ) ↔
        klein ((γ : Γ)⁻¹ • w) ∈ dirichletVertexCone Γ o F hD
          (incidentVertexIndex Γ hf o F hD z hz hv γ) := by
  let j := incidentVertexIndex Γ hf o F hD z hz hv γ
  let v := orderedDirichletVertex Γ o F hD j
  let f : ℍ → ℂ := fun w => klein ((γ : Γ)⁻¹ • w)
  have hmap : f z = v := incidentVertexIndex_spec Γ hf o F hD z hz hv γ
  have hfinite : ‖v‖ < 1 := by
    rw [← hmap]
    exact klein_norm_lt_one _
  obtain ⟨δ, hδ, _, hcone⟩ := exists_klein_cell_corner_radius Γ hf o F hD j hfinite
  have hcont : Continuous f :=
    continuous_klein.comp ((OrbitSurface.isometry_action Γ (γ : Γ)⁻¹).continuous)
  have hopen : IsOpen (f ⁻¹' ball v δ) := isOpen_ball.preimage hcont
  have hzU : z ∈ f ⁻¹' ball v δ := by
    change f z ∈ ball v δ
    rw [hmap]
    simpa using hδ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hzU)
  refine ⟨r, hr, ?_⟩
  intro w hw
  rw [dirichletTile, mem_smul_set_iff_inv_smul_mem]
  constructor
  · intro hm
    have hpair : f w ∈ (klein '' dirichletCell Γ o) ∩ ball v δ :=
      ⟨⟨(γ : Γ)⁻¹ • w, hm, rfl⟩, hball hw⟩
    rw [hcone] at hpair
    exact hpair.1
  · intro hm
    have hpair : f w ∈ dirichletVertexCone Γ o F hD j ∩ ball v δ := ⟨hm, hball hw⟩
    rw [← hcone] at hpair
    obtain ⟨y, hy, he⟩ := hpair.1
    have hey : y = (γ : Γ)⁻¹ • w := klein_injective he
    exact hey ▸ hy

/-- The actual incident set is finite, so the true cone pullbacks hold on one common
original H2 ball. No cyclic-star coverage or angle sum is an input or conclusion. -/
theorem exists_common_incident_corner_radius (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F) :
    ∃ r : ℝ, 0 < r ∧ ∀ γ : incidentTiles Γ o z, ∀ w ∈ ball z r,
      w ∈ dirichletTile Γ o (γ : Γ) ↔
        klein ((γ : Γ)⁻¹ • w) ∈ dirichletVertexCone Γ o F hD
          (incidentVertexIndex Γ hf o F hD z hz hv γ) := by
  let radius := fun γ : incidentTiles Γ o z =>
    Classical.choose (exists_incident_tile_corner_radius Γ hf o F hD z hz hv γ)
  have hpos (γ : incidentTiles Γ o z) : 0 < radius γ :=
    (Classical.choose_spec (exists_incident_tile_corner_radius Γ hf o F hD z hz hv γ)).1
  have hopen : IsOpen (⋂ γ : incidentTiles Γ o z, ball z (radius γ)) :=
    isOpen_iInter_of_finite (fun _ => isOpen_ball)
  have hzU : z ∈ ⋂ γ : incidentTiles Γ o z, ball z (radius γ) :=
    mem_iInter.mpr (fun γ => mem_ball_self (hpos γ))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hzU)
  refine ⟨r, hr, ?_⟩
  intro γ w hw
  exact (Classical.choose_spec (exists_incident_tile_corner_radius Γ hf o F hD z hz hv γ)).2
    w (mem_iInter.mp (hball hw) γ)

/-- The exact original local tile star and all its genuine finite-corner cone pullbacks
hold simultaneously on one original metric ball. This is not a ν-cycle identification. -/
theorem exists_actual_incident_corner_star (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F) :
    ∃ r : ℝ, 0 < r ∧
      (∀ γ : Γ, (ball z r ∩ dirichletTile Γ o γ).Nonempty ↔ γ ∈ incidentTiles Γ o z) ∧
      ∀ γ : incidentTiles Γ o z, ∀ w ∈ ball z r,
        w ∈ dirichletTile Γ o (γ : Γ) ↔
          klein ((γ : Γ)⁻¹ • w) ∈ dirichletVertexCone Γ o F hD
            (incidentVertexIndex Γ hf o F hD z hz hv γ) := by
  obtain ⟨a, ha, hstar⟩ := exists_incident_tile_radius Γ o z
  obtain ⟨b, hb, hcones⟩ := exists_common_incident_corner_radius Γ hf o F hD z hz hv
  refine ⟨min a b, lt_min ha hb, ?_, ?_⟩
  · intro γ
    constructor
    · rintro ⟨w, hw, ht⟩
      exact (hstar γ).mp ⟨w, ball_subset_ball (min_le_left a b) hw, ht⟩
    · intro hγ
      exact ⟨z, mem_ball_self (lt_min ha hb), (mem_incidentTiles Γ o z γ).mp hγ⟩
  · intro γ w hw
    exact hcones γ w (ball_subset_ball (min_le_right a b) hw)

end WP.Geometry.HyperbolicDirichlet
