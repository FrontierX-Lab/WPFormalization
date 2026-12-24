import Papers.WP.Proof.Geometry.DirichletTailBoundary
import Mathlib.Topology.Compactness.LocallyFinite

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- Actual primitive matrices whose true closed eighth-cusp lifts meet the
same original cell. This retains every different lift, not just cusp classes. -/
def meetingPrimitiveLifts (Γ : Subgroup SL(2, ℝ)) (o : ℍ) : Set Γ :=
  {γ | γ ∈ primitiveParabolics Γ ∧ (closedCuspLift Γ γ ∩ dirichletCell Γ o).Nonempty}

theorem meetingPrimitiveLifts_finite (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) :
    (meetingPrimitiveLifts Γ o).Finite := by
  have hfinite := (locallyFinite_deckDisplacementSublevels Γ (1 / 4)).finite_nonempty_inter_compact
    (isCompact_actualCoreLift Γ hf o)
  apply hfinite.subset
  intro γ hγ
  exact (closedCuspLift_meets_cell_iff_core Γ o ho γ hγ.1).mp hγ.2

/-- A finite list actually enumerating all original primitive matrix lifts
that meet the cell; finiteness has been proved, not supplied. -/
def finiteMeetingPrimitiveLifts (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) : Finset Γ :=
  (meetingPrimitiveLifts_finite Γ hf o ho).toFinset

@[simp] theorem mem_finiteMeetingPrimitiveLifts (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) (γ : Γ) :
    γ ∈ finiteMeetingPrimitiveLifts Γ hf o ho ↔
      γ ∈ primitiveParabolics Γ ∧ (closedCuspLift Γ γ ∩ dirichletCell Γ o).Nonempty := by
  simp only [finiteMeetingPrimitiveLifts, Set.Finite.mem_toFinset,
    meetingPrimitiveLifts, mem_ofPred_eq]

/-- Extensional actual closed horoballs remove any generator/conjugator
repetitions without assuming a finite end-indexing interface. -/
def meetingClosedCuspLifts (Γ : Subgroup SL(2, ℝ)) (o : ℍ) : Set (Set ℍ) :=
  closedCuspLift Γ '' meetingPrimitiveLifts Γ o

theorem meetingClosedCuspLifts_finite (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) :
    (meetingClosedCuspLifts Γ o).Finite := (meetingPrimitiveLifts_finite Γ hf o ho).image _

theorem mem_meetingClosedCuspLifts (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (H : Set ℍ) :
    H ∈ meetingClosedCuspLifts Γ o ↔ ∃ γ : Γ, γ ∈ primitiveParabolics Γ ∧
      H = closedCuspLift Γ γ ∧ (H ∩ dirichletCell Γ o).Nonempty := by
  constructor
  · rintro ⟨γ, ⟨hγ, hmeet⟩, rfl⟩
    exact ⟨γ, hγ, rfl, hmeet⟩
  · rintro ⟨γ, hγ, rfl, hmeet⟩
    exact ⟨γ, ⟨hγ, hmeet⟩, rfl⟩

end WP.Geometry.HyperbolicDirichlet
