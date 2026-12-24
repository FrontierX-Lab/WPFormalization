import Papers.WP.Proof.Geometry.ActualCommonChartCones

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.CircularSectors WP.Geometry.CornerCones

namespace WP.Geometry.HyperbolicDirichlet

/-- Every direction can be scaled by a genuinely positive factor into any actual ball. -/
theorem exists_positive_scaled_direction (q v : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ q + t • v ∈ ball q ε := by
  let t := ε / (2 * (‖v‖ + 1))
  have hd : 0 < 2 * (‖v‖ + 1) := by positivity
  have ht : 0 < t := div_pos hε hd
  have he : t * (‖v‖ + 1) = ε / 2 := by dsimp only [t]; field_simp
  have hn : ‖t • v‖ < ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith
  refine ⟨t, ht, ?_⟩
  simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left] using hn

/-- The actual finite common-chart cones cover all real directions. Coverage is derived
by shrinking a true direction into the actual locally tiled neighborhood. -/
theorem incidentChartCones_cover (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F) :
    (⋃ γ : incidentTiles Γ o z, incidentChartCone Γ hf o F hD z hz hv γ) = univ := by
  obtain ⟨ε, hε, _, _, hgerms, hcover⟩ :=
    exists_incident_common_chart_radius Γ hf o F hD z hz hv
  ext v
  constructor
  · intro _
    trivial
  · intro _
    obtain ⟨t, ht, hball⟩ := exists_positive_scaled_direction (klein z) v ε hε
    have hu : klein z + t • v ∈ ⋃ γ : incidentTiles Γ o z,
        ball (klein z) ε ∩ klein '' dirichletTile Γ o (γ : Γ) := by
      rw [← hcover]
      exact hball
    obtain ⟨γ, hγ⟩ := mem_iUnion.mp hu
    have hm := (hgerms γ (klein z + t • v) hball).mp hγ.2
    have hs : t • v ∈ incidentChartCone Γ hf o F hD z hz hv γ := by
      simpa only [add_sub_cancel_left] using hm
    exact mem_iUnion.mpr ⟨γ, (positive_smul_mem_cone_iff _ _ v t ht).mp hs⟩

/-- Distinct true tile cones have disjoint genuine interiors in the one real Klein chart.
The proof shrinks interior directions into actual open tile pieces and invokes original
H2 tile interior disjointness, rather than assuming a cone tiling table. -/
theorem incidentChartCones_interiors_disjoint (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F) :
    Pairwise (fun γ δ : incidentTiles Γ o z =>
      Disjoint (interior (incidentChartCone Γ hf o F hD z hz hv γ))
        (interior (incidentChartCone Γ hf o F hD z hz hv δ))) := by
  obtain ⟨ε, hε, hdisk, _, hgerms, _⟩ :=
    exists_incident_common_chart_radius Γ hf o F hD z hz hv
  intro γ δ hne
  apply Set.disjoint_left.mpr
  intro v hγ hδ
  obtain ⟨t, ht, hx⟩ := exists_positive_scaled_direction (klein z) v ε hε
  let x := klein z + t • v
  have hxdisc : x ∈ ball (0 : ℂ) 1 := hdisk hx
  have hxnorm : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hxdisc
  let w : ℍ := ⟨inverseKlein x, inverseKlein_im_pos x hxnorm⟩
  have hw : klein w = x := klein_inverseKlein x hxnorm
  have hint (η : incidentTiles Γ o z)
      (hη : v ∈ interior (incidentChartCone Γ hf o F hD z hz hv η)) :
      w ∈ interior (dirichletTile Γ o (η : Γ)) := by
    let O : Set ℂ := ball (klein z) ε ∩
      (fun y : ℂ => y - klein z) ⁻¹' interior (incidentChartCone Γ hf o F hD z hz hv η)
    have ho : IsOpen O := isOpen_ball.inter
      (isOpen_interior.preimage (continuous_id.sub continuous_const))
    have hsub : O ⊆ klein '' dirichletTile Γ o (η : Γ) := by
      intro y hy
      exact (hgerms η y hy.1).mpr (interior_subset hy.2)
    have hpre : klein ⁻¹' O ⊆ dirichletTile Γ o (η : Γ) := by
      intro y hy
      obtain ⟨a, ha, he⟩ := hsub hy
      have hay : a = y := klein_injective he
      exact hay ▸ ha
    have hopen : IsOpen (klein ⁻¹' O) := ho.preimage continuous_klein
    have hwO : w ∈ klein ⁻¹' O := by
      change klein w ∈ O
      rw [hw]
      refine ⟨hx, ?_⟩
      change x - klein z ∈ interior (incidentChartCone Γ hf o F hD z hz hv η)
      dsimp only [x]
      rw [add_sub_cancel_left]
      exact positive_smul_mem_cone_interior _ _ v t ht hη
    exact interior_maximal hpre hopen hwO
  have hneq : (γ : Γ) ≠ (δ : Γ) := fun he => hne (Subtype.ext he)
  exact Set.disjoint_left.mp (interiors_dirichletTiles_disjoint Γ o hneq) (hint γ hγ) (hint δ hδ)

/-- Actual unit-circle cone pieces cover the true circle; adjacency, winding and angle
sums remain separate geometric obligations. -/
theorem incidentChartCones_unit_circle_cover (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F) :
    (⋃ γ : incidentTiles Γ o z,
      sphere (0 : ℂ) 1 ∩ incidentChartCone Γ hf o F hD z hz hv γ) = sphere (0 : ℂ) 1 := by
  rw [← inter_iUnion, incidentChartCones_cover Γ hf o F hD z hz hv, inter_univ]

/-- The common-chart direction cover and true interior disjointness are realized on the
same actually constructed original core center and finite Dirichlet polygon. -/
theorem exists_actual_common_chart_cone_tiling (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈
        WP.Geometry.HyperbolicCusps.deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, ∃ hD : dirichletCell Γ o = finiteDirichletRegion Γ o F,
        ∀ z : ℍ, ∀ hz : z ∈ dirichletCell Γ o, ∀ hv : klein z ∈ dirichletVertices Γ o F,
          (⋃ γ : incidentTiles Γ o z, incidentChartCone Γ hf o F hD z hz hv γ) = univ ∧
          Pairwise (fun γ δ : incidentTiles Γ o z =>
            Disjoint (interior (incidentChartCone Γ hf o F hD z hz hv γ))
              (interior (incidentChartCone Γ hf o F hD z hz hv δ))) := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  exact ⟨o, ho, F, hD, fun z hz hv =>
    ⟨incidentChartCones_cover Γ hf o F hD z hz hv,
      incidentChartCones_interiors_disjoint Γ hf o F hD z hz hv⟩⟩

end WP.Geometry.HyperbolicDirichlet
