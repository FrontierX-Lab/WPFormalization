import Papers.WP.Proof.Geometry.ActualIncidentCyclicNeighbors
import Papers.WP.Proof.Geometry.FinitePermutationQuotients

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise
open Set
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

/-- Exactly the genuinely finite original polygon vertex indices, retaining the same full
ordered polygon outside this subtype. -/
abbrev actualFiniteVertexIndex (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :=
  {i : Fin (dirichletVertices Γ o F).card // ‖orderedDirichletVertex Γ o F hD i‖ < 1}

/-- The actual ν permutation restricted using its already proved finite-type invariance. -/
def actualFiniteVertexPermutation (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    Equiv.Perm (actualFiniteVertexIndex Γ o F hD) :=
  (actualVertexCycle Γ hf o F hD).subtypePerm (fun i => by
    simpa only [Function.iterate_one] using (actualVertexCycle_types Γ hf o F hD i 1).1)

/-- True equivalence classes of the genuine restricted ν permutation. -/
abbrev actualFiniteVertexCycleClasses (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :=
  Quotient (Equiv.Perm.SameCycle.setoid (actualFiniteVertexPermutation Γ hf o F hD))

def actualFiniteVertexCycleClass (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : actualFiniteVertexIndex Γ o F hD) : actualFiniteVertexCycleClasses Γ hf o F hD :=
  Quotient.mk _ i

/-- This is a finite quotient cardinality; no Euler characteristic or genus is defined. -/
def actualFiniteVertexCycleCount (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) : ℕ :=
  Nat.card (actualFiniteVertexCycleClasses Γ hf o F hD)

theorem actualFiniteVertexCycleClass_eq_iff (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i j : actualFiniteVertexIndex Γ o F hD) :
    actualFiniteVertexCycleClass Γ hf o F hD i = actualFiniteVertexCycleClass Γ hf o F hD j ↔
      (actualVertexCycle Γ hf o F hD).SameCycle i j := by
  change Quotient.mk _ i = Quotient.mk _ j ↔ _
  rw [Quotient.eq]
  exact Equiv.Perm.sameCycle_subtypePerm

theorem actual_finite_of_same_cycle (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : actualFiniteVertexIndex Γ o F hD) (j : Fin (dirichletVertices Γ o F).card)
    (hij : (actualVertexCycle Γ hf o F hD).SameCycle i j) :
    ‖orderedDirichletVertex Γ o F hD j‖ < 1 := by
  obtain ⟨k, hk⟩ := hij.exists_nat_pow_eq
  have hh : (actualVertexCycle Γ hf o F hD)^[k] i = j := by
    simpa only [Equiv.Perm.coe_pow] using hk
  rw [← hh]
  exact (actualVertexCycle_types Γ hf o F hD i k).1.mpr i.2

theorem exists_original_point_of_finite_vertex (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : actualFiniteVertexIndex Γ o F hD) :
    ∃ z : ℍ, klein z = orderedDirichletVertex Γ o F hD i ∧ z ∈ dirichletCell Γ o := by
  have hm : orderedDirichletVertex Γ o F hD i ∈ klein '' dirichletCell Γ o := by
    rw [klein_image_cell_full Γ o F hD]
    exact ⟨by simpa using i.2, (orderedDirichletVertex_mem_extremePoints Γ o F hD i).1⟩
  obtain ⟨z, hz, he⟩ := hm
  exact ⟨z, he, hz⟩

/-- The actual finite ν-class fiber is bijective with the genuine original Γ vertex orbit,
using the proved incident-link exhaustion; there is no orbit-exhaustion input. -/
def actualFiniteCycleFiberEquivOrbit (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : actualFiniteVertexIndex Γ o F hD) (z : ℍ)
    (hK : klein z = orderedDirichletVertex Γ o F hD i) (hz : z ∈ dirichletCell Γ o) :
    {j : actualFiniteVertexIndex Γ o F hD //
      actualFiniteVertexCycleClass Γ hf o F hD j = actualFiniteVertexCycleClass Γ hf o F hD i} ≃
        vertexOrbitIndices Γ o F hD z := by
  have hv : klein z ∈ dirichletVertices Γ o F := by
    rw [hK]
    exact (dirichletVertexEnumeration Γ o F hD i).2
  have hunit : (1 : Γ) ∈ incidentTiles Γ o z := by
    rw [mem_incidentTiles, dirichletTile]
    simpa only [one_smul] using hz
  let γ : incidentTiles Γ o z := ⟨1, hunit⟩
  have hindex : incidentVertexIndex Γ hf o F hD z hz hv γ = i := by
    have hh : klein z = orderedDirichletVertex Γ o F hD
        (incidentVertexIndex Γ hf o F hD z hz hv γ) := by
      simpa only [γ, inv_one, one_smul] using incidentVertexIndex_spec Γ hf o F hD z hz hv γ
    exact orderedDirichletVertex_injective Γ o F hD (hh.symm.trans hK)
  have horbit (j : Fin (dirichletVertices Γ o F).card) :
      j ∈ vertexOrbitIndices Γ o F hD z ↔ (actualVertexCycle Γ hf o F hD).SameCycle i j := by
    simpa only [hindex] using actual_vertex_orbit_iff_same_cycle Γ hf o F hD z hz hv γ j
  have hclass (j : actualFiniteVertexIndex Γ o F hD) :
      actualFiniteVertexCycleClass Γ hf o F hD j = actualFiniteVertexCycleClass Γ hf o F hD i ↔
        (j : Fin (dirichletVertices Γ o F).card) ∈ vertexOrbitIndices Γ o F hD z := by
    rw [actualFiniteVertexCycleClass_eq_iff]
    exact Equiv.Perm.sameCycle_comm.trans (horbit j).symm
  refine {toFun := fun j => ⟨j.1, (hclass j.1).mp j.2⟩
          invFun := fun j => ⟨⟨j.1, actual_finite_of_same_cycle Γ hf o F hD i j
            ((horbit j).mp j.2)⟩, (hclass _).mpr j.2⟩
          left_inv := ?_, right_inv := ?_}
  · intro j
    exact Subtype.ext (Subtype.ext rfl)
  · intro j
    exact Subtype.ext rfl

end WP.Geometry.HyperbolicDirichlet
