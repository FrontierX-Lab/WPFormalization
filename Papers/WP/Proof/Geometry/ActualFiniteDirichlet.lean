import Papers.WP.Proof.Geometry.DirichletLocalFiniteCover
import Papers.WP.Proof.Geometry.RelativeClopenExhaustion

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- The actual full cell equals a finite intersection of original orbit
halfspaces. The open-neighbourhood condition is removed by true connectedness,
not by a presumed global bound on the finite candidate. -/
theorem exists_finite_dirichlet_region (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) :
    ∃ F : Finset Γ, dirichletCell Γ o = finiteDirichletRegion Γ o F := by
  obtain ⟨F, U, hU, hDU, hlocal⟩ := exists_finite_candidate_open_neighbourhood Γ hf o ho
  refine ⟨F, eq_candidate_of_open_local_equality _ _ U (isClosed_dirichletCell Γ o)
    (isPreconnected_finiteRegion Γ o F) hU (dirichletCell_subset_finiteRegion Γ o F)
    hDU hlocal ⟨o, center_mem_dirichletCell Γ o⟩⟩

/-- Exact global finite comparisons for the same original center and cell,
with no restriction on the point z in the original upper half-plane. -/
theorem exists_finite_dirichlet_comparisons (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) :
    ∃ F : Finset Γ, ∀ z : ℍ,
      z ∈ dirichletCell Γ o ↔ ∀ a ∈ F, dist z o ≤ dist z (a • o) := by
  obtain ⟨F, he⟩ := exists_finite_dirichlet_region Γ hf o ho
  exact ⟨F, fun z => by rw [he]; rfl⟩

/-- Under only the original discrete/free finite-area hypotheses, choose a
true core lift and obtain the original full upper-half-plane finite cut. -/
theorem exists_actual_center_finite_dirichlet (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, ∀ z : ℍ,
        z ∈ dirichletCell Γ o ↔ ∀ a ∈ F, dist z o ≤ dist z (a • o) := by
  obtain ⟨p, hp⟩ := nonempty_actualCore Γ hf
  obtain ⟨o, rfl⟩ := OrbitSurface.projection_surjective Γ p
  exact ⟨o, hp, exists_finite_dirichlet_comparisons Γ hf o hp⟩

end WP.Geometry.HyperbolicDirichlet
