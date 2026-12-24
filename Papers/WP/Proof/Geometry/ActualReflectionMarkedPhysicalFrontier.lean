import Papers.WP.Proof.Geometry.ActualCoreEscapingHyperbolicFrontier
import Papers.WP.Proof.Geometry.ActualPantsReflectionCore

/-! The primitive labelled positive reflection words lie on the same
actual finite-area core frontier. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Topology
open Set

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CompactCoreBoundary
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial Axial.Classification PrimitiveAxisBridge

/-- In the same rank-two deck realization, the original escaping positive
word has its full genuine axis on the original convex core frontier. -/
theorem effectiveReflectionDeck_escaping_axis_subset_frontier
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : FreeGroup Bool ≃* Γ) (d : Γ) (hd : 2 < |Matrix.trace (d : SL(2, ℝ)).val|)
    (hEsc : ∀ K : Set (OrbitSurface Γ), IsCompact K →
      ∃ x : ℍ, ∃ p : Path x (d • x), ∀ t, OrbitSurface.projection Γ (p t) ∉ K) :
    range (hyperbolicAxis (d : SL(2, ℝ)) hd) ⊆
      frontier (CoreCover.coreDomain (effectiveReflectionDeck Γ)) := by
  let G := effectiveReflectionDeck Γ
  let : DiscreteTopology G := effectiveReflectionDeck_discrete Γ
  let : IsCancelSMul G ℍ := effectiveReflectionDeck_free Γ
  let l := effectiveReflectionDeck_lift Γ
  let C := CoreCover.coreDomain G
  obtain ⟨⟨o, ho⟩, hGeo, hArea, hFrontier⟩ := effectiveReflectionDeck_core_geometry Γ f
  have hi : Invariant Γ C := WP.V5.Stage1.FGCore.core_invariant G l
  have hc : IsClosed C := CoreCover.coreDomain_closed G
  have hconv : GeodesicallyConvex C := CoreCover.coreDomain_convex G
  have hB := boundary_compact_of_projected_frontier Γ C hi hc hFrontier
  exact actual_escaping_hyperbolic_axis_subset_frontier Γ C hi hc hconv hGeo o ho hB hArea d hd hEsc

/-- The original primitive class of the positive end belongs to the actual
boundary-class catalogue of the same reflection core. -/
theorem effectiveReflectionDeck_escaping_boundary_class
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : FreeGroup Bool ≃* Γ) (d : Γ) (hd : 2 < |Matrix.trace (d : SL(2, ℝ)).val|)
    (hp : ∀ g : Γ, ∀ m : ℕ, 2 ≤ m → g ^ m ≠ d)
    (hEsc : ∀ K : Set (OrbitSurface Γ), IsCompact K →
      ∃ x : ℍ, ∃ p : Path x (d • x), ∀ t, OrbitSurface.projection Γ (p t) ∉ K) :
    let C := CoreCover.coreDomain (effectiveReflectionDeck Γ)
    Classes.trace Γ (Classes.classOf Γ (primitiveAxis Γ d hd hp)) ⊆
      frontier (imageDomain Γ C) := by
  let G := effectiveReflectionDeck Γ
  let : IsCancelSMul G ℍ := effectiveReflectionDeck_free Γ
  let l := effectiveReflectionDeck_lift Γ
  let C := CoreCover.coreDomain G
  have hi : Invariant Γ C := WP.V5.Stage1.FGCore.core_invariant G l
  have hFront := effectiveReflectionDeck_escaping_axis_subset_frontier Γ f d hd hEsc
  change Classes.trace Γ (Classes.classOf Γ (primitiveAxis Γ d hd hp)) ⊆
    frontier (imageDomain Γ C)
  intro y hy
  rw [Classes.trace_classOf] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [← mem_preimage, preimage_frontier Γ C hi]
  exact hFront hz

end WP.V5.Local.BorderedSource
