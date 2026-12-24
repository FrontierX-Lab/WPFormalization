import Papers.WP.Proof.Geometry.ActualVertexCyclePeriods

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- The actual matrix word around the smallest cycle of the actual vertex permutation. -/
def actualVertexHolonomy (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : Γ :=
  actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i)

/-- At a finite vertex the true whole-cycle word is the identity, by its actual H2 fixed
point and the original free Γ action. No presentation relation is supplied. -/
theorem actualVertexHolonomy_eq_one_of_finite (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card)
    (hi : ‖orderedDirichletVertex Γ o F hD i‖ < 1) :
    actualVertexHolonomy Γ hf o F hD i = 1 := by
  let v := orderedDirichletVertex Γ o F hD i
  let z : ℍ := ⟨inverseKlein v, inverseKlein_im_pos v hi⟩
  let γ := actualVertexHolonomy Γ hf o F hD i
  have hz : klein z = v := klein_inverseKlein v hi
  have hfix : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) v = v :=
    actualVertexCycle_word_fixes_vertex Γ hf o F hD i
  have hh : klein ((γ : SL(2, ℝ)) • z) = klein z := by
    change klein ((Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) • z) = klein z
    rw [← kleinAction_klein, hz]
    exact hfix
  have hact : γ • z = z := klein_injective hh
  exact IsCancelSMul.eq_one_of_smul hact

/-- The identity is the original SL2 matrix identity, not only equality of a projective
boundary action or equality modulo its center. -/
theorem actualVertexHolonomy_matrix_eq_one_of_finite (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card)
    (hi : ‖orderedDirichletVertex Γ o F hD i‖ < 1) :
    (actualVertexHolonomy Γ hf o F hD i : SL(2, ℝ)) = 1 := by
  rw [actualVertexHolonomy_eq_one_of_finite Γ hf o F hD i hi]
  rfl

/-- Same actual-core center and global polygon: actual words, positive smallest cycles,
actual fixed vertices, finite/ideal preservation and true finite-vertex word identities. -/
theorem exists_actual_dirichlet_vertex_cycle_words (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, ∃ hD : dirichletCell Γ o = finiteDirichletRegion Γ o F,
        ∀ i : Fin (dirichletVertices Γ o F).card,
          0 < actualVertexPeriod Γ hf o F hD i ∧
          actualVertexPeriod Γ hf o F hD i ≤ (dirichletVertices Γ o F).card ∧
          kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
            (actualVertexHolonomy Γ hf o F hD i : SL(2, ℝ)))
            (orderedDirichletVertex Γ o F hD i) = orderedDirichletVertex Γ o F hD i ∧
          (‖orderedDirichletVertex Γ o F hD i‖ < 1 → actualVertexHolonomy Γ hf o F hD i = 1) ∧
          ∀ k : ℕ,
            kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
              (actualVertexWord Γ hf o F hD i k : SL(2, ℝ)))
                (orderedDirichletVertex Γ o F hD i) =
              orderedDirichletVertex Γ o F hD ((actualVertexCycle Γ hf o F hD)^[k] i) ∧
            (‖orderedDirichletVertex Γ o F hD ((actualVertexCycle Γ hf o F hD)^[k] i)‖ < 1 ↔
              ‖orderedDirichletVertex Γ o F hD i‖ < 1) ∧
            (‖orderedDirichletVertex Γ o F hD ((actualVertexCycle Γ hf o F hD)^[k] i)‖ = 1 ↔
              ‖orderedDirichletVertex Γ o F hD i‖ = 1) := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  refine ⟨o, ho, F, hD, ?_⟩
  intro i
  refine ⟨actualVertexPeriod_pos Γ hf o F hD i, actualVertexPeriod_le_card Γ hf o F hD i,
    actualVertexCycle_word_fixes_vertex Γ hf o F hD i,
    actualVertexHolonomy_eq_one_of_finite Γ hf o F hD i, ?_⟩
  intro k
  exact ⟨actualVertexWord_action Γ hf o F hD i k, actualVertexCycle_types Γ hf o F hD i k⟩

end WP.Geometry.HyperbolicDirichlet
