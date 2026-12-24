import Papers.WP.Proof.Geometry.ActualIdealCycleFrames

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

/-- The actual endpoint-reversing side map identifies next support in one frame with
previous support at ν(i) in the transported frame. Thus the TRUE direction is l_i=r_νi. -/
theorem ideal_support_endpoint_across_side (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ)) :
    idealCornerRight Γ o F hD (actualVertexCycle Γ hf o F hD i)
      ((((actualEdgeLabel Γ hf o F hD i)⁻¹ : Γ) : SL(2, ℝ)) * P) =
        idealCornerLeft Γ o F hD i P := by
  let p := orderedDirichletVertex Γ o F hD
  let next := finRotate (dirichletVertices Γ o F).card
  let a := actualEdgeLabel Γ hf o F hD i
  have hn (k : Fin (dirichletVertices Γ o F).card) : p k ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right]
    exact dirichletVertices_norm_le_one Γ hf o F hD _
      (dirichletVertexEnumeration Γ o F hD k).2
  have he : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ)))⁻¹ (p (next i)) =
      p (actualEdgePairing Γ hf o F hD i) := by
    simpa only [Subgroup.coe_inv, map_inv] using
      (actualEdgePairing_endpoints_reverse Γ hf o F hD i).2
  have hback : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ)))
      (p (actualEdgePairing Γ hf o F hD i)) = p (next i) := by
    rw [← he]
    simpa only [inv_inv] using kleinAction_inv_closedDisk
      (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ)))⁻¹ (hn (next i))
  change idealVerticalCoordinate (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
      ((((a⁻¹ : Γ) : SL(2, ℝ)) * P)⁻¹))
        (p (next.symm (actualVertexCycle Γ hf o F hD i)))) = _
  rw [actualVertexCycle_apply, next.symm_apply_apply, mul_inv_rev, Subgroup.coe_inv, inv_inv,
    slKleinAction_mul_closed _ _ (hn _), hback]
  rfl

/-- The right endpoint at the next actual word-frame equals the left endpoint at the
current one, for the same original cyclic support pair and original matrix labels. -/
theorem actualIdealCycle_right_succ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ)) (k : ℕ) :
    idealCornerRight Γ o F hD ((actualVertexCycle Γ hf o F hD)^[k+1] i)
        (actualVertexCycleFrame Γ hf o F hD i P (k+1)) =
      idealCornerLeft Γ o F hD ((actualVertexCycle Γ hf o F hD)^[k] i)
        (actualVertexCycleFrame Γ hf o F hD i P k) := by
  rw [Function.iterate_succ_apply', actualVertexCycleFrame_succ]
  exact ideal_support_endpoint_across_side Γ hf o F hD _ _

/-- True positive widths force strict one-direction advance along the actual ideal
cycle. This uses no horocycle tiling, desired winding or ideal orbit exhaustiveness. -/
theorem actualIdealCycle_right_strictAnti (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hPole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) :
    StrictAnti (fun k : ℕ => idealCornerRight Γ o F hD
      ((actualVertexCycle Γ hf o F hD)^[k] i) (actualVertexCycleFrame Γ hf o F hD i P k)) := by
  apply strictAnti_nat_of_succ_lt
  intro k
  rw [actualIdealCycle_right_succ]
  exact (exists_ideal_corner_high_strip Γ hf o F hD _ _
    (actualVertexCycleFrame_pole Γ hf o F hD i P hPole k)).1

/-- The original actual word around a genuine ideal vertex's smallest whole ν cycle
cannot be the identity: that would return both its original frame and endpoint, contrary
to the strictly decreasing actual support coordinates. -/
theorem actualIdealCycle_word_ne_one_of_frame (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hPole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) :
    actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i) ≠ 1 := by
  intro hword
  have hh := actualIdealCycle_right_strictAnti Γ hf o F hD i P hPole
    (actualVertexPeriod_pos Γ hf o F hD i)
  have hframe : actualVertexCycleFrame Γ hf o F hD i P
      (actualVertexPeriod Γ hf o F hD i) = P := by
    rw [actualVertexCycleFrame, hword, Subgroup.coe_one, one_mul]
  dsimp only at hh
  rw [actualVertexCycle_period, hframe, Function.iterate_zero_apply,
    actualVertexCycleFrame_zero] at hh
  exact (lt_irrefl _ hh)

end WP.Geometry.HyperbolicDirichlet
