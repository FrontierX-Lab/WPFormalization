import Papers.WP.Proof.Geometry.KleinClosedDiskGroupAction

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

/-- The actual endpoint identifications determine this finite vertex permutation. -/
def actualVertexCycle (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    Equiv.Perm (Fin (dirichletVertices Γ o F).card) :=
  finRotate (dirichletVertices Γ o F).card * actualEdgePairing Γ hf o F hD

theorem actualVertexCycle_apply (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    actualVertexCycle Γ hf o F hD i =
      finRotate (dirichletVertices Γ o F).card (actualEdgePairing Γ hf o F hD i) := rfl

/-- Successive inverse labels are multiplied on the left, in the order of their true
successive actions on the original starting vertex. Each word is an actual Γ element. -/
def actualVertexWord (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (k : ℕ) : Γ :=
  Nat.rec (1 : Γ) (fun n word =>
    (actualEdgeLabel Γ hf o F hD ((actualVertexCycle Γ hf o F hD)^[n] i))⁻¹ * word) k

theorem actualVertexWord_mem (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (k : ℕ) :
    (actualVertexWord Γ hf o F hD i k : SL(2, ℝ)) ∈ Γ :=
  (actualVertexWord Γ hf o F hD i k).2

/-- The actual finite word, not a formal presentation relation, transports the original
closed-disk vertex to its successive true cyclic vertex. -/
theorem actualVertexWord_action (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (k : ℕ) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (actualVertexWord Γ hf o F hD i k : SL(2, ℝ)))
      (orderedDirichletVertex Γ o F hD i) =
        orderedDirichletVertex Γ o F hD ((actualVertexCycle Γ hf o F hD)^[k] i) := by
  have hn : orderedDirichletVertex Γ o F hD i ∈ closedBall (0 : ℂ) 1 := by
    have hh : ‖orderedDirichletVertex Γ o F hD i‖ ≤ 1 :=
      dirichletVertices_norm_le_one Γ hf o F hD _ (dirichletVertexEnumeration Γ o F hD i).2
    simpa using hh
  induction k with
  | zero =>
    change kleinAction (1 : GL (Fin 2) ℝ) (orderedDirichletVertex Γ o F hD i) =
      orderedDirichletVertex Γ o F hD i
    exact kleinAction_one_closed hn
  | succ k ih =>
    simp only [actualVertexWord] at ih
    rw [actualVertexWord, Subgroup.coe_mul, slKleinAction_mul_closed _ _ hn, ih]
    rw [(actualEdgePairing_endpoints_reverse Γ hf o F hD
      ((actualVertexCycle Γ hf o F hD)^[k] i)).1]
    rw [Function.iterate_succ_apply']
    rfl

end WP.Geometry.HyperbolicDirichlet
