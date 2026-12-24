import Papers.WP.Proof.Geometry.DirichletArea

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

/-- The original metric Dirichlet tile, indexed by the original group element. -/
def dirichletTile (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (γ : Γ) : Set ℍ :=
  γ • dirichletCell Γ o

theorem isClosed_dirichletTile (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (γ : Γ) :
    IsClosed (dirichletTile Γ o γ) := by
  rw [dirichletTile, ← dirichletCell_smul]
  exact isClosed_dirichletCell Γ (γ • o)

/-- A tile meeting the true unit ball must come from an actual bounded orbit mover. -/
theorem tile_meets_unitBall_displacement (Γ : Subgroup SL(2, ℝ)) (o z : ℍ) (γ : Γ)
    (hmeet : (ball z 1 ∩ dirichletTile Γ o γ).Nonempty) :
    dist o (γ • o) ≤ 2 * (dist o z + 1) := by
  obtain ⟨w, hw, htile⟩ := hmeet
  have hw' : dist z w < 1 := by simpa only [mem_ball, dist_comm] using hw
  have hnearest := (mem_smul_dirichletCell_iff Γ o w γ).mp htile 1
  rw [one_smul] at hnearest
  have h0 := dist_triangle o w (γ • o)
  have h1 := dist_triangle o z w
  rw [dist_comm w o] at hnearest
  linarith

/-- The incident original elements form a genuine finite set, not a supplied tile list. -/
theorem incident_dirichletTiles_finite (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o z : ℍ) : Set.Finite {γ : Γ | z ∈ dirichletTile Γ o γ} := by
  apply (boundedMovers_finite Γ o (dist o z + 1)).subset
  intro γ hγ
  exact tile_meets_unitBall_displacement Γ o z γ ⟨z, by simp, hγ⟩

def incidentTiles (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o z : ℍ) : Finset Γ :=
  (incident_dirichletTiles_finite Γ o z).toFinset

@[simp] theorem mem_incidentTiles (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o z : ℍ) (γ : Γ) : γ ∈ incidentTiles Γ o z ↔ z ∈ dirichletTile Γ o γ := by
  simp only [incidentTiles, Set.Finite.mem_toFinset, mem_ofPred_eq]

theorem incidentTiles_nonempty (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o z : ℍ) :
    (incidentTiles Γ o z).Nonempty := by
  obtain ⟨γ, hγ⟩ := exists_mem_translate_dirichletCell Γ o z
  exact ⟨γ, (mem_incidentTiles Γ o z γ).mpr hγ⟩

end WP.Geometry.HyperbolicDirichlet
