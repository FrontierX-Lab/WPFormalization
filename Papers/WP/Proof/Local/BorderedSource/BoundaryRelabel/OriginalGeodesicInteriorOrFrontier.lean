import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinVertexStar
import Papers.WP.Proof.Geometry.CompactConvexTrueFaces
import Mathlib.Analysis.Convex.Topology

/-! An entire actual geodesic carried by a closed convex chamber is
either an interior geodesic throughout or lies on its whole frontier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.GeodesicNeighborhood (klein_image_isometric_interval)

private theorem klein_axis_mem_openSegment (a : ℝ → ℍ) (ha : Isometry a)
    {s t u : ℝ} (h : t ∈ uIcc s u) (hs : t ≠ s) (hu : t ≠ u) :
    klein (a t) ∈ openSegment ℝ (klein (a s)) (klein (a u)) := by
  have hSeg : klein (a t) ∈ segment ℝ (klein (a s)) (klein (a u)) :=
    (klein_image_isometric_interval a ha s u) ▸ mem_image_of_mem _ (mem_image_of_mem _ h)
  obtain ⟨r,v,hr,hv,hsum,he⟩ := hSeg
  refine ⟨r,v,lt_of_le_of_ne hr ?_,lt_of_le_of_ne hv ?_,hsum,he⟩
  · intro h0
    rw [←h0,zero_add] at hsum
    rw [←h0,hsum,zero_smul,one_smul,zero_add] at he
    exact hu (ha.injective (klein_injective he.symm))
  · intro h0
    rw [←h0,add_zero] at hsum
    rw [←h0,hsum,one_smul,zero_smul,add_zero] at he
    exact hs (ha.injective (klein_injective he.symm))

/-- If one point of a complete actual geodesic lies in the interior of
a Klein-convex domain containing it, every point does. -/
theorem whole_original_geodesic_interior_of_one_point
    (C : Set ℍ) (hC : Convex ℝ (klein '' C))
    (a : ℝ → ℍ) (ha : Isometry a) (hA : range a ⊆ C)
    (s : ℝ) (hs : a s ∈ interior C) :
    range a ⊆ interior C := by
  rintro _ ⟨t,rfl⟩
  by_cases hst : t = s
  · exact hst ▸ hs
  let u : ℝ := t+(t-s)
  have ht : t ∈ uIcc s u := by
    rcases lt_or_gt_of_ne hst with h | h
    · rw [uIcc_of_ge (show u ≤ s by dsimp [u]; linarith)]
      exact ⟨by dsimp [u]; linarith,h.le⟩
    · rw [uIcc_of_le (show s ≤ u by dsimp [u]; linarith)]
      exact ⟨h.le,by dsimp [u]; linarith⟩
  have htu : t ≠ u := by intro he; dsimp [u] at he; exact hst (by linarith)
  have hs' : klein (a s) ∈ interior (klein '' C) := by
    change a s ∈ klein ⁻¹' interior (klein '' C)
    rw [preimage_interior_klein_image]
    exact hs
  have hU : klein (a u) ∈ klein '' C := mem_image_of_mem _ (hA (mem_range_self u))
  have hkt : klein (a t) ∈ interior (klein '' C) :=
    hC.openSegment_interior_self_subset_interior hs' hU (klein_axis_mem_openSegment a ha ht hst htu)
  exact (preimage_interior_klein_image C) ▸ hkt

/-- The exact two possibilities for a contained entire physical
geodesic. A nonboundary primitive in a genuine chamber is interior. -/
theorem original_geodesic_interior_or_frontier
    (C : Set ℍ) (hClosed : IsClosed C) (hC : Convex ℝ (klein '' C))
    (a : ℝ → ℍ) (ha : Isometry a) (hA : range a ⊆ C) :
    range a ⊆ interior C ∨ range a ⊆ frontier C := by
  by_cases h : ∃ s, a s ∈ interior C
  · obtain ⟨s,hs⟩ := h
    exact Or.inl (whole_original_geodesic_interior_of_one_point C hC a ha hA s hs)
  · refine Or.inr ?_
    rintro _ ⟨s,rfl⟩
    rw [frontier,hClosed.closure_eq]
    exact ⟨hA (mem_range_self s),fun hs => h ⟨s,hs⟩⟩

#print axioms whole_original_geodesic_interior_of_one_point
#print axioms original_geodesic_interior_or_frontier

end WP.V5.BoundaryRelabelProposal
