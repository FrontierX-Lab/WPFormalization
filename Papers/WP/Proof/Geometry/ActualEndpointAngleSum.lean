import Papers.WP.Proof.Geometry.ActualVertexAngleSplit

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

/-- True finite cyclic reindexing assembles both actual fan endpoint-angle families into
all actual polygon-vertex angles, with the closing edge and all ideal vertices retained. -/
theorem sum_actual_dirichlet_endpoint_angles (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    ∑ i : Fin (dirichletVertices Γ o F).card,
      (closedDiskVertexAngle (orderedDirichletVertex Γ o F hD i) (klein o)
          (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) +
        closedDiskVertexAngle
          (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))
            (klein o) (orderedDirichletVertex Γ o F hD i)) =
      ∑ i, actualDirichletVertexAngle Γ o F hD i := by
  let p := orderedDirichletVertex Γ o F hD
  let ρ := finRotate (dirichletVertices Γ o F).card
  let G := fun i => closedDiskVertexAngle (p i) (klein o) (p (ρ.symm i))
  let H := fun i => closedDiskVertexAngle (p i) (klein o) (p (ρ i))
  have hright (i) : closedDiskVertexAngle (p (ρ i)) (klein o) (p i) = G (ρ i) := by
    dsimp only [G]
    rw [ρ.symm_apply_apply]
  change (∑ i, (H i + closedDiskVertexAngle (p (ρ i)) (klein o) (p i))) = _
  simp_rw [hright]
  rw [Finset.sum_add_distrib, Equiv.sum_comp ρ G, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm]
  exact actual_dirichlet_vertex_angle_split Γ hf o F hD i

end WP.Geometry.HyperbolicDirichlet
