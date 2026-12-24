import Papers.WP.Proof.Geometry.ActualTileStarNeighborhood

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric MeasureTheory

namespace WP.Geometry.HyperbolicDirichlet

theorem measurableSet_dirichletTile (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (γ : Γ) :
    MeasurableSet (dirichletTile Γ o γ) := (isClosed_dirichletTile Γ o γ).measurableSet

/-- Every original translated tile has genuinely Poincare-null frontier. -/
theorem volume_frontier_dirichletTile (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (γ : Γ) : volume (frontier (dirichletTile Γ o γ)) = 0 := by
  rw [dirichletTile, ← dirichletCell_smul]
  exact volume_frontier_dirichletCell Γ (γ • o)

theorem dirichletTile_ae_interior (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (γ : Γ) :
    dirichletTile Γ o γ =ᵐ[volume] interior (dirichletTile Γ o γ) := by
  rw [dirichletTile, ← dirichletCell_smul]
  exact dirichletCell_ae_interior Γ (γ • o)

theorem dirichletTile_piece_ae_interior (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (A : Set ℍ) (γ : Γ) :
    A ∩ dirichletTile Γ o γ =ᵐ[volume] A ∩ interior (dirichletTile Γ o γ) := by
  filter_upwards [dirichletTile_ae_interior Γ o γ] with w hw
  simp only [mem_inter_iff, hw]

/-- True interiors are disjoint for distinct original group labels. -/
theorem interiors_dirichletTiles_disjoint (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (o : ℍ) : Pairwise (fun γ δ : Γ =>
      Disjoint (interior (dirichletTile Γ o γ)) (interior (dirichletTile Γ o δ))) :=
  interiors_translates_disjoint Γ o

/-- Entire closed tile pieces overlap only in original Poincare-null sets. -/
theorem dirichletTile_pieces_aedisjoint (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (A : Set ℍ) :
    Pairwise (fun γ δ : Γ => AEDisjoint volume (A ∩ dirichletTile Γ o γ)
      (A ∩ dirichletTile Γ o δ)) := by
  intro γ δ hne
  exact ((isFundamentalDomain_dirichletCell Γ o).aedisjoint hne).mono
    inter_subset_right inter_subset_right

end WP.Geometry.HyperbolicDirichlet
