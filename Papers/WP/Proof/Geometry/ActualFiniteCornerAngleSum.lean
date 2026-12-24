import Papers.WP.Proof.Geometry.FiniteConePartitionAngles
import Papers.WP.Proof.Geometry.IncidentPoincareConeAngles

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set InnerProductGeometry
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.CircularSectors WP.Geometry.EuclideanConvexFan WP.Geometry.ConeAnglePartitions

namespace WP.Geometry.HyperbolicDirichlet

/-- The angles at all true inverse finite vertices in the actual original local tile star
sum to2π. The entire cone partition is transported by the same original L_z before the
proved SL derivative invariance identifies each vertex's own Poincare angle. -/
theorem sum_incident_actual_vertex_angles (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F) :
    ∑ γ : incidentTiles Γ o z,
      actualDirichletVertexAngle Γ o F hD (incidentVertexIndex Γ hf o F hD z hz hv γ) =
        2 * Real.pi := by
  let rays := incidentChartRays Γ hf o F hD z hz hv
  let a := fun γ => (rays γ).1
  let b := fun γ => (rays γ).2
  let e := closedKleinTangentEquiv z
  have hcross (γ : incidentTiles Γ o z) : 0 < cross (a γ) (b γ) :=
    incidentChartRays_cross_pos Γ hf o F hD z hz hv γ
  have hc := incidentChartCones_cover Γ hf o F hD z hz hv
  have hd := incidentChartCones_interiors_disjoint Γ hf o F hD z hz hv
  simp only [incidentChartCone_eq_positive_rays] at hc hd
  have hfull := linearEquiv_cones_cover e a b hc
  have hdisj := linearEquiv_cones_interiors_disjoint e a b hd
  have h := finite_cone_angles_sum_two_pi (fun γ => e (a γ)) (fun γ => e (b γ))
    (fun γ => closedKleinTangentMap_cross_pos z _ _ (hcross γ)) hfull hdisj
  have he (γ : incidentTiles Γ o z) : angle (e (a γ)) (e (b γ)) =
      actualDirichletVertexAngle Γ o F hD (incidentVertexIndex Γ hf o F hD z hz hv γ) :=
    incident_poincare_angle_eq_vertex Γ hf o F hD z hz hv γ
  simpa only [he] using h

/-- The accepted genuine incidence/orbit bijection gives the same angle sum on exactly
all original finite polygon vertices in the original Γ orbit. No ν-exhaustion is assumed. -/
theorem sum_vertex_orbit_actual_angles (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F) :
    ∑ j : vertexOrbitIndices Γ o F hD z, actualDirichletVertexAngle Γ o F hD j =
      2 * Real.pi := by
  have he := Equiv.sum_comp (incidentVertexEquiv Γ hf o F hD z hz hv)
    (fun j : vertexOrbitIndices Γ o F hD z => actualDirichletVertexAngle Γ o F hD j)
  change (∑ γ : incidentTiles Γ o z,
    actualDirichletVertexAngle Γ o F hD (incidentVertexIndex Γ hf o F hD z hz hv γ)) = _ at he
  rw [← he]
  exact sum_incident_actual_vertex_angles Γ hf o F hD z hz hv

/-- The same actually constructed original eighth-core center and polygon realize every
finite actual vertex orbit angle sum; no additional geometric interface is requested. -/
theorem exists_actual_finite_corner_angle_sums (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈
        WP.Geometry.HyperbolicCusps.deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, ∃ hD : dirichletCell Γ o = finiteDirichletRegion Γ o F,
        ∀ z : ℍ, ∀ hz : z ∈ dirichletCell Γ o, ∀ hv : klein z ∈ dirichletVertices Γ o F,
          (∑ γ : incidentTiles Γ o z,
            actualDirichletVertexAngle Γ o F hD (incidentVertexIndex Γ hf o F hD z hz hv γ)) =
              2 * Real.pi := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  exact ⟨o, ho, F, hD, sum_incident_actual_vertex_angles Γ hf o F hD⟩

end WP.Geometry.HyperbolicDirichlet
