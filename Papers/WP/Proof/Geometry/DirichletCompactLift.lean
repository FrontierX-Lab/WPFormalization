import Papers.WP.Proof.Geometry.HyperbolicDirichletOrbit

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.OrbitSurface

namespace WP.Geometry.HyperbolicDirichlet

/-- The original quotient distance agrees with the original upstairs distance
from the center on precisely the same actual Dirichlet cell. -/
theorem dist_projection_center_eq (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o z : ℍ) (hz : z ∈ dirichletCell Γ o) :
    dist (projection Γ o) (projection Γ z) = dist o z := by
  rw [dist_comm (projection Γ o), dist_comm o]
  apply le_antisymm (dist_projection_le Γ z o)
  obtain ⟨γ, hγ⟩ := exists_dist_projection_eq Γ z o
  rw [hγ]
  exact hz γ

/-- Restricting to the actual Dirichlet cell is essential here; this is not
the unrestricted inverse image of a compact quotient set. -/
def dirichletLift (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (K : Set (OrbitSurface Γ)) : Set ℍ :=
  dirichletCell Γ o ∩ projection Γ ⁻¹' K

theorem projection_image_dirichletLift (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o : ℍ) (K : Set (OrbitSurface Γ)) : projection Γ '' dirichletLift Γ o K = K := by
  apply subset_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  · intro x hx
    obtain ⟨z, hz, he⟩ := projection_dirichletCell_surjective Γ o x
    exact ⟨z, ⟨hz, show projection Γ z ∈ K from he.symm ▸ hx⟩, he⟩

theorem isClosed_dirichletLift (Γ : Subgroup SL(2, ℝ)) (o : ℍ)
    (K : Set (OrbitSurface Γ)) (hK : IsClosed K) : IsClosed (dirichletLift Γ o K) :=
  (isClosed_dirichletCell Γ o).inter (hK.preimage (continuous_projection Γ))

theorem dirichletLift_subset_closedBall (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o : ℍ) (K : Set (OrbitSurface Γ)) (R : ℝ)
    (hK : K ⊆ closedBall (projection Γ o) R) : dirichletLift Γ o K ⊆ closedBall o R := by
  intro z hz
  have h := hK hz.2
  rw [mem_closedBall, dist_comm (projection Γ z), dist_projection_center_eq Γ o z hz.1,
    dist_comm o] at h
  exact h

theorem isCompact_dirichletLift (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o : ℍ) (K : Set (OrbitSurface Γ)) (hK : IsCompact K) :
    IsCompact (dirichletLift Γ o K) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (projection Γ o)
  exact (isCompact_closedBall o R).of_isClosed_subset
    (isClosed_dirichletLift Γ o K hK.isClosed) (dirichletLift_subset_closedBall Γ o K R hR)

/-- One constructed finite true mover set cuts out the entire compact lift.
No global finite-sidedness is asserted for the full cell. -/
theorem compact_dirichletLift_finite_cut (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o : ℍ) (K : Set (OrbitSurface Γ)) (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ dirichletLift Γ o K =
      (projection Γ ⁻¹' K ∩ closedBall o R) ∩
        {z | ∀ γ ∈ localMovers Γ o R, dist z o ≤ dist z (γ • o)} := by
  obtain ⟨R, hpos, hR⟩ := hK.isBounded.subset_closedBall_lt 0 (projection Γ o)
  refine ⟨R, hpos, ?_⟩
  ext z
  constructor
  · intro hz
    exact ⟨⟨hz.2, dirichletLift_subset_closedBall Γ o K R hR hz⟩,
      fun γ _ => hz.1 γ⟩
  · rintro ⟨⟨hKz, hball⟩, hf⟩
    refine ⟨(mem_dirichletCell_iff_local Γ o z R hball).mpr ?_, hKz⟩
    intro γ hγ
    exact hf γ (by simpa only [mem_localMovers, boundedMovers, mem_ofPred_eq] using hγ)

end WP.Geometry.HyperbolicDirichlet
