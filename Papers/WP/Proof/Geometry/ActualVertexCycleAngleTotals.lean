import Papers.WP.Proof.Geometry.ActualFiniteVertexCycles
import Papers.WP.Proof.Geometry.ActualFiniteCornerAngleSum

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.FinitePermutationQuotients

namespace WP.Geometry.HyperbolicDirichlet

open Classical in
/-- Every true finite ν-class fiber has original Poincare vertex angles summing to2π,
by the genuine Γ-orbit identification and the original finite-corner angle theorem. -/
theorem sum_actual_finite_cycle_fiber_angles (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (q : actualFiniteVertexCycleClasses Γ hf o F hD) :
    ∑ j : {j : actualFiniteVertexIndex Γ o F hD //
      actualFiniteVertexCycleClass Γ hf o F hD j = q},
        actualDirichletVertexAngle Γ o F hD j.1 = 2 * Real.pi := by
  induction q using Quotient.inductionOn with
  | h i =>
    change (∑ j : {j : actualFiniteVertexIndex Γ o F hD //
      actualFiniteVertexCycleClass Γ hf o F hD j = actualFiniteVertexCycleClass Γ hf o F hD i},
        actualDirichletVertexAngle Γ o F hD j.1) = 2 * Real.pi
    obtain ⟨z, hK, hz⟩ := exists_original_point_of_finite_vertex Γ o F hD i
    have hv : klein z ∈ dirichletVertices Γ o F := by
      rw [hK]
      exact (dirichletVertexEnumeration Γ o F hD i).2
    let e := actualFiniteCycleFiberEquivOrbit Γ hf o F hD i z hK hz
    have hs := Equiv.sum_comp e
      (fun j : vertexOrbitIndices Γ o F hD z => actualDirichletVertexAngle Γ o F hD j)
    change (∑ j : {j : actualFiniteVertexIndex Γ o F hD //
      actualFiniteVertexCycleClass Γ hf o F hD j = actualFiniteVertexCycleClass Γ hf o F hD i},
        actualDirichletVertexAngle Γ o F hD j.1) = _ at hs
    rw [hs]
    exact sum_vertex_orbit_actual_angles Γ hf o F hD z hz hv

open Classical in
/-- The actual finite quotient partitions the complete finite vertex sum, with no
supplied list of cycles or angle-partition identity. -/
theorem sum_finite_actual_vertex_angles_eq_cycle_count (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    ∑ i : actualFiniteVertexIndex Γ o F hD, actualDirichletVertexAngle Γ o F hD i =
      2 * Real.pi * (actualFiniteVertexCycleCount Γ hf o F hD : ℝ) := by
  rw [sum_quotient_fibers
    (Equiv.Perm.SameCycle.setoid (actualFiniteVertexPermutation Γ hf o F hD))]
  change (∑ q : actualFiniteVertexCycleClasses Γ hf o F hD,
    ∑ j : {j : actualFiniteVertexIndex Γ o F hD //
      actualFiniteVertexCycleClass Γ hf o F hD j = q}, actualDirichletVertexAngle Γ o F hD j.1) = _
  simp_rw [sum_actual_finite_cycle_fiber_angles Γ hf o F hD]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    actualFiniteVertexCycleCount, Nat.card_eq_fintype_card]
  ring

/-- The unchanged ideal-angle convention contributes zero at every excluded norm-one
vertex. All finite and ideal original vertices, including the closing index, are retained
in the total before the actual finite quotient cardinality is substituted. -/
theorem sum_actual_vertex_angles_eq_cycle_count (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    ∑ i : Fin (dirichletVertices Γ o F).card, actualDirichletVertexAngle Γ o F hD i =
      2 * Real.pi * (actualFiniteVertexCycleCount Γ hf o F hD : ℝ) := by
  classical
  have hs := Fintype.sum_subtype_add_sum_subtype
    (fun i : Fin (dirichletVertices Γ o F).card => ‖orderedDirichletVertex Γ o F hD i‖ < 1)
    (actualDirichletVertexAngle Γ o F hD)
  have hz : (∑ j : {i : Fin (dirichletVertices Γ o F).card //
      ¬ ‖orderedDirichletVertex Γ o F hD i‖ < 1}, actualDirichletVertexAngle Γ o F hD j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hn := dirichletVertices_norm_le_one Γ hf o F hD _
      (dirichletVertexEnumeration Γ o F hD j).2
    have he : ‖orderedDirichletVertex Γ o F hD j‖ = 1 :=
      le_antisymm hn (le_of_not_gt j.2)
    unfold actualDirichletVertexAngle
    exact closedDiskVertexAngle_ideal _ _ _ he
  rw [hz, add_zero] at hs
  rw [← hs]
  exact sum_finite_actual_vertex_angles_eq_cycle_count Γ hf o F hD

end WP.Geometry.HyperbolicDirichlet
