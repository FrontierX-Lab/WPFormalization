import Papers.WP.Proof.Geometry.ActualIdealCornerStrips

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

/-- Actual SL frames along the true vertex cycle, transported by the original Γ words. -/
def actualVertexCycleFrame (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ)) (k : ℕ) : SL(2, ℝ) :=
  (actualVertexWord Γ hf o F hD i k : SL(2, ℝ)) * P

theorem actualVertexCycleFrame_zero (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ)) :
    actualVertexCycleFrame Γ hf o F hD i P 0 = P := by
  change (1 : SL(2, ℝ)) * P = P
  exact one_mul P

theorem actualVertexCycleFrame_succ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ)) (k : ℕ) :
    actualVertexCycleFrame Γ hf o F hD i P (k+1) =
      (((actualEdgeLabel Γ hf o F hD ((actualVertexCycle Γ hf o F hD)^[k] i)) : Γ) :
        SL(2, ℝ))⁻¹ * actualVertexCycleFrame Γ hf o F hD i P k := by
  change (((((actualEdgeLabel Γ hf o F hD ((actualVertexCycle Γ hf o F hD)^[k] i))⁻¹ *
    actualVertexWord Γ hf o F hD i k : Γ) : SL(2, ℝ))) * P) = _
  rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
  rfl

/-- Every successive genuine frame has its own actual ideal cycle vertex as its pole. -/
theorem actualVertexCycleFrame_pole (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hPole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) (k : ℕ) :
    orderedDirichletVertex Γ o F hD ((actualVertexCycle Γ hf o F hD)^[k] i) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
        (actualVertexCycleFrame Γ hf o F hD i P k)) Complex.I := by
  rw [actualVertexCycleFrame, slKleinAction_mul_closed _ _ (by simp), ← hPole]
  exact (actualVertexWord_action Γ hf o F hD i k).symm

end WP.Geometry.HyperbolicDirichlet
