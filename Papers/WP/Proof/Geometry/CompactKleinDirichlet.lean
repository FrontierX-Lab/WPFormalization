import Papers.WP.Proof.Geometry.FullKleinFiniteRegion

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- A closed convex set inside the actual Euclidean closed disk is recovered
from its open-disk cut, provided the cut contains a true point. -/
theorem closure_convex_disk_cut (S : Set ℂ) (hclosed : IsClosed S) (hconv : Convex ℝ S)
    (hsub : S ⊆ closedBall (0 : ℂ) 1) (c : ℂ) (hcS : c ∈ S) (hcB : c ∈ ball (0 : ℂ) 1) :
    closure (ball (0 : ℂ) 1 ∩ S) = S := by
  apply subset_antisymm (closure_minimal inter_subset_right hclosed)
  intro x hx
  have hcI : c ∈ interior (closedBall (0 : ℂ) 1) := by
    simpa only [interior_closedBall'] using hcB
  have hsegB : openSegment ℝ c x ⊆ ball (0 : ℂ) 1 := by
    simpa only [interior_closedBall'] using
      (convex_closedBall (0 : ℂ) 1).openSegment_interior_self_subset_interior hcI (hsub hx)
  have hsegS := hconv.openSegment_subset hcS hx
  have hseg : openSegment ℝ c x ⊆ ball (0 : ℂ) 1 ∩ S := fun z hz => ⟨hsegB hz, hsegS hz⟩
  exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ℝ c x))

theorem closure_klein_cell_eq_full (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    closure (klein '' dirichletCell Γ o) = fullKleinPolyhedron Γ o F := by
  rw [klein_image_cell_full Γ o F hD]
  exact closure_convex_disk_cut _ (isClosed_fullKleinPolyhedron Γ o F)
    (convex_fullKleinPolyhedron Γ o F) (fullKleinPolyhedron_subset_disk Γ hf o F hD)
    (klein o) (interior_subset (klein_center_interior_full Γ o F hD))
    (by simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one o)

/-- The same original finite comparison list supplies a compact whole-space
Klein polyhedron, with no hidden disk cut and no outside-disk points. -/
theorem exists_compact_full_klein_region (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) :
    ∃ F : Finset Γ, dirichletCell Γ o = finiteDirichletRegion Γ o F ∧
      fullKleinPolyhedron Γ o F ⊆ closedBall (0 : ℂ) 1 ∧
      IsCompact (fullKleinPolyhedron Γ o F) ∧
      closure (klein '' dirichletCell Γ o) = fullKleinPolyhedron Γ o F := by
  obtain ⟨F, hD⟩ := exists_finite_dirichlet_region Γ hf o ho
  exact ⟨F, hD, fullKleinPolyhedron_subset_disk Γ hf o F hD,
    isCompact_fullKleinPolyhedron Γ hf o F hD, closure_klein_cell_eq_full Γ hf o F hD⟩

theorem exists_actual_compact_full_klein_region (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, dirichletCell Γ o = finiteDirichletRegion Γ o F ∧
        fullKleinPolyhedron Γ o F ⊆ closedBall (0 : ℂ) 1 ∧
        IsCompact (fullKleinPolyhedron Γ o F) ∧
        closure (klein '' dirichletCell Γ o) = fullKleinPolyhedron Γ o F := by
  obtain ⟨p, hp⟩ := nonempty_actualCore Γ hf
  obtain ⟨o, rfl⟩ := OrbitSurface.projection_surjective Γ p
  exact ⟨o, hp, exists_compact_full_klein_region Γ hf o hp⟩

end WP.Geometry.HyperbolicDirichlet
