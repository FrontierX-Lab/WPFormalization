import Papers.WP.Proof.Geometry.FiniteClosedCoverChains

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Relation
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.EuclideanConvexFan WP.Geometry.CircularSectors WP.Geometry.CornerCones

namespace WP.Geometry.HyperbolicDirichlet

/-- The actual next-endpoint chord direction of the true inverse vertex. -/
def incidentNextVector (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ : incidentTiles Γ o z) : ℂ :=
  let j := incidentVertexIndex Γ hf o F hD z hz hv γ
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ)))
    (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)) - klein z

/-- The actual previous-endpoint chord direction, including ideal endpoints. -/
def incidentPrevVector (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ : incidentTiles Γ o z) : ℂ :=
  let j := incidentVertexIndex Γ hf o F hD z hz hv γ
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ)))
    (orderedDirichletVertex Γ o F hD ((finRotate (dirichletVertices Γ o F).card).symm j)) - klein z

theorem incident_chart_cross_pos (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ : incidentTiles Γ o z) :
    0 < cross (incidentNextVector Γ hf o F hD z hz hv γ)
      (incidentPrevVector Γ hf o F hD z hz hv γ) := by
  let j := incidentVertexIndex Γ hf o F hD z hz hv γ
  let p := orderedDirichletVertex Γ o F hD
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ))
  let next := finRotate (dirichletVertices Γ o F).card
  have hn (k : Fin (dirichletVertices Γ o F).card) : ‖p k‖ ≤ 1 :=
    dirichletVertices_norm_le_one Γ hf o F hD _ (dirichletVertexEnumeration Γ o F hD k).2
  have hbase : kleinAction g (p j) = klein z := by
    have hj : klein ((γ : Γ)⁻¹ • z) = p j := incidentVertexIndex_spec Γ hf o F hD z hz hv γ
    rw [← hj, kleinAction_klein]
    change klein ((γ : Γ) • ((γ : Γ)⁻¹ • z)) = klein z
    rw [smul_inv_smul]
  have hd : g.val.det = 1 := by simp [g]
  have hc := (kleinAction_orient_sign_closed g (p j) (p (next j)) (p (next.symm j))
    (hn _) (hn _) (hn _)).1.mpr (by
      simpa only [hd, one_pow, one_mul] using
        (show 0 < orient (p j) (p (next j)) (p (next.symm j)) from
          actual_corner_cross_pos Γ hf o F hD j))
  change 0 < cross (kleinAction g (p (next j)) - kleinAction g (p j))
    (kleinAction g (p (next.symm j)) - kleinAction g (p j)) at hc
  rw [hbase] at hc
  exact hc

theorem incidentChartCone_eq_next_prev (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ : incidentTiles Γ o z) :
    incidentChartCone Γ hf o F hD z hz hv γ =
      positiveCone (incidentNextVector Γ hf o F hD z hz hv γ)
        (incidentPrevVector Γ hf o F hD z hz hv γ) := positiveCone_comm _ _

theorem isClosed_incidentChartCone (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ : incidentTiles Γ o z) : IsClosed (incidentChartCone Γ hf o F hD z hz hv γ) := by
  rw [incidentChartCone_eq_next_prev]
  exact isClosed_positiveCone _ _ (incident_chart_cross_pos Γ hf o F hD z hz hv γ)

theorem incident_circle_piece_nonempty (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ : incidentTiles Γ o z) :
    (sphere (0 : ℂ) 1 ∩ incidentChartCone Γ hf o F hD z hz hv γ).Nonempty := by
  let a := incidentNextVector Γ hf o F hD z hz hv γ
  let b := incidentPrevVector Γ hf o F hD z hz hv γ
  have hab : 0 < cross a b := incident_chart_cross_pos Γ hf o F hD z hz hv γ
  have ha : a ≠ 0 := by intro he; simp [he, cross] at hab
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
  refine ⟨‖a‖⁻¹ • a, ?_, ?_⟩
  · rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  · rw [incidentChartCone_eq_next_prev]
    change ‖a‖⁻¹ • a ∈ positiveCone a b
    exact ⟨‖a‖⁻¹, 0, (inv_pos.mpr hn).le, le_rfl, by rw [zero_smul, add_zero]⟩

/-- The actual finite incident circle-link intersection graph is connected. Both the
nonempty closed members and the whole-circle cover are derived on the original objects. -/
theorem actual_incident_link_chain (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ δ : incidentTiles Γ o z) :
    TransGen (fun a b : incidentTiles Γ o z =>
      ((sphere (0 : ℂ) 1 ∩ incidentChartCone Γ hf o F hD z hz hv a) ∩
        (sphere (0 : ℂ) 1 ∩ incidentChartCone Γ hf o F hD z hz hv b)).Nonempty) γ δ := by
  apply WP.Geometry.FiniteClosedCovers.transGen_intersections_of_finite_closed_cover
    (fun a => sphere (0 : ℂ) 1 ∩ incidentChartCone Γ hf o F hD z hz hv a)
  · rw [incidentChartCones_unit_circle_cover]
    apply isPreconnected_sphere
    simp only [Complex.rank_real_complex, Nat.one_lt_ofNat]
  · intro a
    exact isClosed_sphere.inter (isClosed_incidentChartCone Γ hf o F hD z hz hv a)
  · exact incident_circle_piece_nonempty Γ hf o F hD z hz hv γ
  · exact incident_circle_piece_nonempty Γ hf o F hD z hz hv δ

/-- Distinct actual linked tiles share only a true previous/next positive generator ray
of the first tile. This uses the proved actual cone interior-disjointness. -/
theorem actual_shared_direction_is_neighbor_ray (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ δ : incidentTiles Γ o z) (hne : γ ≠ δ) (v : ℂ)
    (hvγ : v ∈ incidentChartCone Γ hf o F hD z hz hv γ)
    (hvδ : v ∈ incidentChartCone Γ hf o F hD z hz hv δ) (hv0 : v ≠ 0) :
    (∃ r : ℝ, 0 < r ∧ v = r • incidentNextVector Γ hf o F hD z hz hv γ) ∨
      ∃ r : ℝ, 0 < r ∧ v = r • incidentPrevVector Γ hf o F hD z hz hv γ := by
  have hd := incidentChartCones_interiors_disjoint Γ hf o F hD z hz hv hne
  simp only [incidentChartCone_eq_next_prev] at hvγ hvδ hd
  exact shared_cone_direction_eq_generator _ _ _ _ v
    (incident_chart_cross_pos Γ hf o F hD z hz hv γ)
    (incident_chart_cross_pos Γ hf o F hD z hz hv δ) hd ⟨hvγ, hvδ⟩ hv0

end WP.Geometry.HyperbolicDirichlet
