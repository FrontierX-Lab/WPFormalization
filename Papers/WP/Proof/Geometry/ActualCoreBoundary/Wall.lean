import Papers.WP.Proof.Geometry.ActualCoreBoundary.Halfplane

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CoreBoundary
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open ConvexDomain

/-- Any full geodesic in the actual closed convex domain meeting a genuine
boundary wall is exactly that wall. No informal transverse-intersection or
unproved additivity principle is used. -/
theorem geodesic_eq_wall_of_meet (C : Set ℍ) (hC : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) (P : SL(2, ℝ))
    (hPC : range (conjugateAxis P) ⊆ C) (s : ℝ) (hs : conjugateAxis P s ∈ i.val) :
    range (conjugateAxis P) = i.val := by
  let Q := wallFrame C o ho i
  have hQ : range (conjugateAxis Q) = i.val := (wallFrame_spec C o ho i).1
  have hside : ∀ u : ℝ, 0 ≤ (Q⁻¹ • conjugateAxis P u).re :=
    fun u => wall_inside_nonneg C hC o ho i _ (hPC ⟨u, rfl⟩)
  have hPQ : range (conjugateAxis P) ⊆ range (conjugateAxis Q) :=
    conjugateAxis_subset_of_one_sided P Q hside s (hQ.symm ▸ hs)
  obtain ⟨a, ha⟩ := hPQ (mem_range_self (0 : ℝ))
  obtain ⟨b, hb⟩ := hPQ (mem_range_self (1 : ℝ))
  have hab : a ≠ b := by
    intro he
    have hP : conjugateAxis P 0 = conjugateAxis P 1 :=
      ha.symm.trans ((congrArg (conjugateAxis Q) he).trans hb)
    have hf := (isometry_conjugateAxis P).injective hP
    norm_num at hf
  have hQP : range (conjugateAxis Q) ⊆ range (conjugateAxis P) :=
    geodesicLine_subset_of_two_points Q P hab ⟨0, ha.symm⟩ ⟨1, hb.symm⟩
  exact (Subset.antisymm hPQ hQP).trans hQ

theorem geodesic_subset_frontier_of_meet_wall (C : Set ℍ) (hC : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) (P : SL(2, ℝ))
    (hPC : range (conjugateAxis P) ⊆ C) (s : ℝ) (hs : conjugateAxis P s ∈ i.val) :
    range (conjugateAxis P) ⊆ frontier C := by
  rw [geodesic_eq_wall_of_meet C hC o ho i P hPC s hs]
  exact i.property.choose_spec.2

end WP.V5.Stage1.CoreBoundary
