import Papers.WP.Proof.Geometry.ActualVertexCycleWords
import Mathlib.Dynamics.PeriodicPts.Lemmas

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

/-- The true smallest positive combinatorial period of the actual vertex permutation. -/
def actualVertexPeriod (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : ℕ :=
  Function.minimalPeriod (actualVertexCycle Γ hf o F hD) i

theorem actualVertexPeriod_pos (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : 0 < actualVertexPeriod Γ hf o F hD i :=
  Function.minimalPeriod_pos_of_mem_periodicPts
    ((actualVertexCycle Γ hf o F hD).injective.mem_periodicPts i)

theorem actualVertexPeriod_le_card (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    actualVertexPeriod Γ hf o F hD i ≤ (dirichletVertices Γ o F).card := by
  simpa only [actualVertexPeriod, Fintype.card_fin] using
    (Function.minimalPeriod_le_card (f := actualVertexCycle Γ hf o F hD) (x := i))

theorem actualVertexCycle_period (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    (actualVertexCycle Γ hf o F hD)^[actualVertexPeriod Γ hf o F hD i] i = i :=
  Function.iterate_minimalPeriod

/-- The smallest period is the same at every actual vertex along the same cycle. -/
theorem actualVertexPeriod_iterate (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (k : ℕ) :
    actualVertexPeriod Γ hf o F hD ((actualVertexCycle Γ hf o F hD)^[k] i) =
      actualVertexPeriod Γ hf o F hD i :=
  Function.minimalPeriod_apply_iterate
    ((actualVertexCycle Γ hf o F hD).injective.mem_periodicPts i) k

/-- Minimality is the ordinary proved finite-permutation minimality, not a relation field. -/
theorem actualVertexCycle_no_early_return (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (k : ℕ) (hk : 0 < k)
    (hret : (actualVertexCycle Γ hf o F hD)^[k] i = i) :
    actualVertexPeriod Γ hf o F hD i ≤ k :=
  Function.IsPeriodicPt.minimalPeriod_le hk hret

/-- Actual finite and ideal types are invariant along every successive cycle step. -/
theorem actualVertexCycle_types (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (k : ℕ) :
    (‖orderedDirichletVertex Γ o F hD ((actualVertexCycle Γ hf o F hD)^[k] i)‖ < 1 ↔
      ‖orderedDirichletVertex Γ o F hD i‖ < 1) ∧
    (‖orderedDirichletVertex Γ o F hD ((actualVertexCycle Γ hf o F hD)^[k] i)‖ = 1 ↔
      ‖orderedDirichletVertex Γ o F hD i‖ = 1) := by
  have hn : ‖orderedDirichletVertex Γ o F hD i‖ ≤ 1 :=
    dirichletVertices_norm_le_one Γ hf o F hD _ (dirichletVertexEnumeration Γ o F hD i).2
  rw [← actualVertexWord_action Γ hf o F hD i k]
  exact ⟨kleinAction_norm_lt_one_iff _ hn, kleinAction_norm_one_iff _ hn⟩

/-- The actual word around the smallest whole cycle fixes the original closed-disk vertex. -/
theorem actualVertexCycle_word_fixes_vertex (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
      (actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i) : SL(2, ℝ)))
      (orderedDirichletVertex Γ o F hD i) = orderedDirichletVertex Γ o F hD i := by
  rw [actualVertexWord_action, actualVertexCycle_period]

end WP.Geometry.HyperbolicDirichlet
