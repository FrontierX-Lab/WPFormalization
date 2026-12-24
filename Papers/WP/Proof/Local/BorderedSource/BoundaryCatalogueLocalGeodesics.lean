import Papers.WP.Proof.Critical.ShortConfigurationRecordingIntersections
import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Surgery
import Papers.WP.Proof.Geometry.ActualCoreBoundary.Wall

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Critical.ShortConfiguration WP.V5.Stage1.FirstExteriorArc WP.V5.Stage1.CoreBoundary

private theorem deck_frontier_image (S : QuotientSurface.{u}) (b : S.Γ) :
    b.val '' frontier S.domain = frontier S.domain := by
  let e := b.val.toHomeomorph
  have h : e '' S.domain = S.domain := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact S.invariant b x hx
    · intro x hx
      refine ⟨(b⁻¹ : S.Γ).val x, S.invariant b⁻¹ x hx, ?_⟩
      change b.val ((b⁻¹ : S.Γ).val x) = x
      exact e.apply_symm_apply x
  change e '' frontier S.domain = _
  rw [e.image_frontier, h]

/-- A complete finite physical boundary catalogue makes the actual upstairs
frontier locally a single geodesic wherever the convex core has interior. -/
theorem boundaryRealization_locallyGeodesic
    (B : BorderedGeometry.{u,v}) (R : BoundaryRealization B)
    (o : ℍ) (ho : o ∈ interior B.surface.domain) :
    LocallyGeodesicBoundary B.surface.domain := by
  let C := B.surface.domain
  let a := fun j => B.curves.representative (R.curve j)
  let axis := fun (j : Fin B.boundaries) (b : B.surface.Γ) => b.val ∘ (a j).axis
  have hIso (j b) : Isometry (axis j b) := b.val.isometry.comp (a j).isometry
  have hAxis (j b) : range (axis j b) ⊆ frontier C := by
    rintro _ ⟨t, rfl⟩
    have hproj : B.surface.project ((a j).axis t) ∈ intrinsicBoundary B := by
      rw [← R.cover]
      exact mem_iUnion.mpr ⟨j, _, mem_range_self t, rfl⟩
    obtain ⟨y, hy, hyeq⟩ := hproj
    have hyC : y ∈ C := B.surface.domain_closed.closure_subset (frontier_subset_closure hy)
    obtain ⟨c, hc⟩ := (B.surface.fibers ((a j).axis t) ((a j).in_domain t) y hyC).mp hyeq.symm
    have ht : (a j).axis t ∈ frontier C := by
      rw [← deck_frontier_image B.surface c⁻¹]
      refine ⟨y, hy, ?_⟩
      rw [← hc]
      exact c.val.symm_apply_apply _
    rw [← deck_frontier_image B.surface b]
    exact ⟨(a j).axis t, ht, rfl⟩
  intro p hp
  let D (j : Fin B.boundaries) := {b : B.surface.Γ |
    dist ((a j).axis 0) (b.val ((a j).axis 0)) ≤ 1 + dist ((a j).axis 0) p + (a j).period}
  have hD (j) : (D j).Finite := B.surface.proper_orbit _ _
  have hCover (x : ℍ) (hx : x ∈ ball p 1) (hfront : x ∈ frontier C) :
      ∃ (j : Fin B.boundaries) (b : B.surface.Γ), b ∈ D j ∧ x ∈ range (axis j b) := by
    have hProj : B.surface.project x ∈ intrinsicBoundary B := ⟨x, hfront, rfl⟩
    rw [← R.cover] at hProj
    obtain ⟨j, hj⟩ := mem_iUnion.mp hProj
    obtain ⟨t, ht, he⟩ := trace_has_period_parameter B (R.curve j) _ hj
    have hxC : x ∈ C := B.surface.domain_closed.closure_subset (frontier_subset_closure hfront)
    obtain ⟨b, hb⟩ := (B.surface.fibers ((a j).axis t) ((a j).in_domain t) x hxC).mp he
    have hdist : dist x (b.val ((a j).axis 0)) ≤ (a j).period := by
      rw [← hb, b.val.isometry.dist_eq, (a j).isometry.dist_eq, Real.dist_eq, sub_zero,
        abs_of_nonneg ht.1]
      exact ht.2.le
    refine ⟨j, b, ?_, ⟨t, hb⟩⟩
    change dist ((a j).axis 0) (b.val ((a j).axis 0)) ≤ _
    have hxp : dist x p < 1 := hx
    linarith [dist_triangle ((a j).axis 0) x (b.val ((a j).axis 0)),
      dist_triangle ((a j).axis 0) p x, dist_comm p x]
  obtain ⟨j₀, b₀, _, hp₀⟩ := hCover p (mem_ball_self (by norm_num)) hp
  obtain ⟨P, hP⟩ := exists_frame_range (axis j₀ b₀) (hIso j₀ b₀)
  let wall : BoundaryWall C := ⟨range (axis j₀ b₀), P, hP.symm, hAxis j₀ b₀⟩
  let bad (j : Fin B.boundaries) (b : B.surface.Γ) : Set ℍ :=
    if p ∈ range (axis j b) then ∅ else range (axis j b)
  let badUnion := ⋃ j, ⋃ b ∈ D j, bad j b
  have hBadClosed : IsClosed badUnion := by
    apply isClosed_iUnion_of_finite
    intro j
    apply (hD j).isClosed_biUnion
    intro b _
    by_cases h : p ∈ range (axis j b)
    · simp only [bad, ite_eq_left h, isClosed_empty]
    · simpa only [bad, ite_eq_right h] using (hIso j b).isClosedEmbedding.isClosed_range
  have hpGood : p ∉ badUnion := by
    simp only [badUnion, mem_iUnion, not_exists]
    intro j b _
    by_cases h : p ∈ range (axis j b)
    · simp only [bad, ite_eq_left h, mem_empty_iff_false, not_false_eq_true]
    · simpa only [bad, ite_eq_right h] using h
  let U : Set ℍ := ball p 1 \ badUnion
  refine ⟨P, U, isOpen_ball.sdiff hBadClosed, ⟨mem_ball_self (by norm_num), hpGood⟩, ?_⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨j, b, hb, hxb⟩ := hCover x hx.1.1 hx.2
    have hpb : p ∈ range (axis j b) := by
      by_contra hn
      exact hx.1.2 (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨b,
        mem_iUnion.mpr ⟨hb, by simpa only [bad, ite_eq_right hn] using hxb⟩⟩⟩)
    obtain ⟨Q, hQ⟩ := exists_frame_range (axis j b) (hIso j b)
    obtain ⟨t, ht⟩ := hQ.subset hpb
    have hInside := (hAxis j b).trans
      (frontier_subset_closure.trans B.surface.domain_closed.closure_subset)
    have hLine := geodesic_eq_wall_of_meet C B.surface.domain_convex o ho wall Q
      (hQ.symm.subset.trans hInside) t (ht ▸ hp₀)
    refine ⟨hx.1, hP.subset ?_⟩
    exact hLine.subset (hQ.subset hxb)
  · intro x hx
    exact ⟨hx.1, hAxis j₀ b₀ (hP.symm.subset hx.2)⟩

end WP.V5.Local.BorderedSource
