import Papers.WP.Proof.Geometry.ActualDirichletTileMeasures
import Papers.WP.Proof.Geometry.ActualOrderedSidePairing

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology ENNReal
open Set Metric MeasureTheory
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

/-- Original Poincare measure is finitely additive on the actual local star pieces. -/
theorem volume_incident_tile_decomposition (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o z : ℍ) (ε : ℝ)
    (hstar : ∀ γ : Γ, (ball z ε ∩ dirichletTile Γ o γ).Nonempty ↔ γ ∈ incidentTiles Γ o z)
    (A : Set ℍ) (hA : MeasurableSet A) (hsub : A ⊆ ball z ε) :
    volume A = ∑ γ : incidentTiles Γ o z, volume (A ∩ dirichletTile Γ o (γ : Γ)) := by
  have hd : Pairwise (fun γ δ : incidentTiles Γ o z =>
      AEDisjoint volume (A ∩ dirichletTile Γ o (γ : Γ))
        (A ∩ dirichletTile Γ o (δ : Γ))) := by
    intro γ δ hne
    exact dirichletTile_pieces_aedisjoint Γ o A (fun hh => hne (Subtype.ext hh))
  have hm (γ : incidentTiles Γ o z) : NullMeasurableSet (A ∩ dirichletTile Γ o (γ : Γ)) volume :=
    (hA.inter (measurableSet_dirichletTile Γ o (γ : Γ))).nullMeasurableSet
  calc
    volume A = volume (⋃ γ : incidentTiles Γ o z, A ∩ dirichletTile Γ o (γ : Γ)) :=
      congrArg volume (subset_eq_incident_tile_pieces Γ o z ε hstar A hsub)
    _ = ∑ γ : incidentTiles Γ o z, volume (A ∩ dirichletTile Γ o (γ : Γ)) := by
      rw [measure_iUnion₀ hd hm, tsum_fintype]

/-- Every actual local piece has finite Poincare area, with no quotient-area assumption. -/
theorem volume_tile_piece_lt_top (Γ : Subgroup SL(2, ℝ)) (o z : ℍ) (ε : ℝ)
    (A : Set ℍ) (hA : A ⊆ ball z ε) (γ : Γ) :
    volume (A ∩ dirichletTile Γ o γ) < ⊤ :=
  (measure_mono (inter_subset_left.trans hA)).trans_lt measure_ball_lt_top

/-- The actual finite local star, its exact cover, true disjoint interiors, null tile
boundaries and original finite Poincare measure decomposition are all proved. -/
theorem exists_actual_dirichlet_local_star (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o z : ℍ) : ∃ ε : ℝ, 0 < ε ∧
      (∀ γ : Γ, (ball z ε ∩ dirichletTile Γ o γ).Nonempty ↔ γ ∈ incidentTiles Γ o z) ∧
      ball z ε = ⋃ γ : incidentTiles Γ o z, ball z ε ∩ dirichletTile Γ o (γ : Γ) ∧
      (∀ γ : incidentTiles Γ o z, volume (frontier (dirichletTile Γ o (γ : Γ))) = 0) ∧
      Pairwise (fun γ δ : incidentTiles Γ o z =>
        Disjoint (ball z ε ∩ interior (dirichletTile Γ o (γ : Γ)))
          (ball z ε ∩ interior (dirichletTile Γ o (δ : Γ)))) ∧
      ∀ A : Set ℍ, MeasurableSet A → A ⊆ ball z ε →
        volume A = ∑ γ : incidentTiles Γ o z, volume (A ∩ dirichletTile Γ o (γ : Γ)) ∧
        ∀ γ : incidentTiles Γ o z, volume (A ∩ dirichletTile Γ o (γ : Γ)) < ⊤ := by
  obtain ⟨ε, hε, hstar⟩ := exists_incident_tile_radius Γ o z
  refine ⟨ε, hε, hstar, ball_eq_incident_tile_pieces Γ o z ε hstar,
    fun γ => volume_frontier_dirichletTile Γ o γ, ?_, ?_⟩
  · intro γ δ hne
    exact (interiors_dirichletTiles_disjoint Γ o
      (fun hh => hne (Subtype.ext hh))).mono inter_subset_right inter_subset_right
  · intro A hA hsub
    exact ⟨volume_incident_tile_decomposition Γ o z ε hstar A hA hsub,
      fun γ => volume_tile_piece_lt_top Γ o z ε A hsub γ⟩

/-- A finite actual extreme vertex is represented by its genuine inverse-Klein H2 point,
which lies in the same original cell and has the proved true finite local tile star. -/
theorem finite_actual_vertex_local_star (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card)
    (hi : ‖orderedDirichletVertex Γ o F hD i‖ < 1) :
    ∃ z : ℍ, klein z = orderedDirichletVertex Γ o F hD i ∧ z ∈ dirichletCell Γ o ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ γ : Γ, (ball z ε ∩ dirichletTile Γ o γ).Nonempty ↔ γ ∈ incidentTiles Γ o z) ∧
        ball z ε = ⋃ γ : incidentTiles Γ o z, ball z ε ∩ dirichletTile Γ o (γ : Γ) ∧
        volume (ball z ε) = ∑ γ : incidentTiles Γ o z,
          volume (ball z ε ∩ dirichletTile Γ o (γ : Γ)) := by
  let v := orderedDirichletVertex Γ o F hD i
  let z : ℍ := ⟨inverseKlein v, inverseKlein_im_pos v hi⟩
  have hz : klein z = v := klein_inverseKlein v hi
  have himg : v ∈ klein '' dirichletCell Γ o := by
    rw [klein_image_cell_full Γ o F hD]
    exact ⟨by simpa using hi, (orderedDirichletVertex_mem_extremePoints Γ o F hD i).1⟩
  obtain ⟨w, hw, hwe⟩ := himg
  have hwz : w = z := klein_injective (hwe.trans hz.symm)
  have hzD : z ∈ dirichletCell Γ o := hwz ▸ hw
  obtain ⟨ε, hε, hstar, hcover, _, _, hmeasure⟩ := exists_actual_dirichlet_local_star Γ o z
  exact ⟨z, hz, hzD, ε, hε, hstar, hcover,
    (hmeasure (ball z ε) measurableSet_ball Subset.rfl).1⟩

end WP.Geometry.HyperbolicDirichlet
