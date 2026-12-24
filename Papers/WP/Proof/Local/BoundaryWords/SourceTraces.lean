import Papers.WP.Proof.Critical.ShortConfigurationRecordingLoopLength
import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorPrimitives

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.BoundaryWords
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.Geometry.HyperbolicModel.FiniteCut

lemma primitiveTrace_isCompact (B : BorderedGeometry.{u,v}) (gamma : B.curves.Primitive) :
    IsCompact (B.curves.trace gamma) := by
  rw [←primitiveLoop_trace]
  exact isCompact_range (primitiveLoop B gamma).map.continuous

lemma source_deck_image_domain (S : QuotientSurface.{u}) (g : S.Γ) :
    g.val '' S.domain=S.domain := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact S.invariant g z hz
  · intro z hz
    refine ⟨(g⁻¹).val z,S.invariant (g⁻¹) z hz,?_⟩
    exact g.val.apply_symm_apply z

lemma source_deck_image_interior (S : QuotientSurface.{u}) (g : S.Γ) :
    g.val '' interior S.domain=interior S.domain :=
  (g.val.toHomeomorph.image_interior S.domain).trans (congrArg interior (source_deck_image_domain S g))

lemma source_project_mem_interior_iff (S : QuotientSurface.{u}) (z : ℍ) (hz : z ∈ S.domain) :
    S.project z ∈ S.project '' interior S.domain ↔ z ∈ interior S.domain := by
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨g,hg⟩ := (S.fibers w (interior_subset hw) z hz).mp he
    have hi : g.val w ∈ interior S.domain := by
      rw [←source_deck_image_interior S g]
      exact ⟨w,hw,rfl⟩
    exact hg ▸ hi
  · exact fun hzI => ⟨z,hzI,rfl⟩

/-- Actual physical interior and boundary are disjoint even for a partial
convex source. This uses its real deck action, not an empty-boundary label. -/
lemma intrinsicInterior_disjoint_intrinsicBoundary (B : BorderedGeometry.{u,v}) :
    Disjoint (intrinsicInterior B) (intrinsicBoundary B) := by
  apply Set.disjoint_left.mpr
  intro p hpI hpB
  obtain ⟨z,hzI,hzP⟩ := hpI
  obtain ⟨w,hwB,hwP⟩ := hpB
  have hzD := interior_subset hzI
  have hwD : w ∈ B.surface.domain :=
    (frontier_subset_closure.trans_eq B.surface.domain_closed.closure_eq) hwB
  obtain ⟨g,hg⟩ := (B.surface.fibers z hzD w hwD).mp (hzP.trans hwP.symm)
  have hi : g.val '' interior B.surface.domain=interior B.surface.domain := by
    exact (g.val.toHomeomorph.image_interior B.surface.domain).trans
      (congrArg interior (source_deck_image_domain B.surface g))
  have hgz : g.val z ∈ interior B.surface.domain := by
    rw [←hi]
    exact ⟨z,hzI,rfl⟩
  exact hwB.2 (hg ▸ hgz)

/-- Each WHOLE actual closed geodesic in a partial convex source lives
either in its physical interior or on its physical boundary. -/
lemma primitiveTrace_interior_or_boundary (B : BorderedGeometry.{u,v}) (gamma : B.curves.Primitive) :
    B.curves.trace gamma ⊆ intrinsicInterior B ∨ B.curves.trace gamma ⊆ intrinsicBoundary B := by
  let a := B.curves.representative gamma
  have hDom : range a.axis ⊆ B.surface.domain := by
    rintro _ ⟨t,rfl⟩
    exact a.in_domain t
  rcases isometric_axis_interior_or_frontier B.surface.domain B.surface.domain_closed
    B.surface.domain_convex a.axis a.isometry hDom with hI | hB
  · left
    rintro p ⟨z,hz,hp⟩
    exact ⟨z,hI hz,hp⟩
  · right
    rintro p ⟨z,hz,hp⟩
    exact ⟨z,hB hz,hp⟩

end WP.V5.Local.BoundaryWords
