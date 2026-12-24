import Papers.WP.Proof.Local.DisjointCarriers.ActualNonsimple
import Papers.WP.Proof.Local.GraphOrbits.Orbits
import Papers.WP.Proof.Local.PreassignedCut.Budget
import Papers.WP.Proof.Spectral.Huang.PrimitiveCarrierSource.Geometry

/-! The original normalized carrier interior is the projection of the
closed convex hull of the actual trace component through a point of the
original axis. Its definition uses only the ambient curve and surface. -/

noncomputable section
set_option autoImplicit false

universe u v

namespace WP.V5.Stage1.DisjointCarriers

open Set
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.GraphOrbits
open WP.V5.CarrierCut WP.V5.CarrierRootedCut WP.V5.Stage1.FinitePrimitive
open WP.V5.Stage1.PrimitiveNetwork WP.V5.Stage1.CarrierSourceExistence
open scoped UpperHalfPlane

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (γ : B.curves.Primitive)

/-- Use the real component through the existing parametrized axis at zero. -/
def canonicalCarrierInterior : Set B.surface.Point :=
  B.surface.project '' interior (closedGeodesicHull (connectedComponentIn
    (B.surface.project ⁻¹' carrier B {γ}) ((B.curves.representative γ).axis 0)))

/-- The explicit projected hull is exactly the intrinsic support constructed
by the actual nonsimple carrier factory. -/
theorem canonicalCarrierInterior_eq_actual (hγ : ¬ SimpleTrace B γ) :
    canonicalCarrierInterior B γ = (nonsimpleCarrierImage B hc l γ hγ).val := by
  let p : B.surface.project ⁻¹' carrier B {γ} :=
    ⟨(B.curves.representative γ).axis 0, singleton_axis_point B γ⟩
  let c := ConnectedComponents.mk p
  have hConn : IsPreconnected (carrier B {γ}) := by
    rw [← actualPrimitiveNetwork_support_carrier B hc l γ]
    exact isPreconnected_iff_preconnectedSpace.mpr (actualPrimitiveNetwork_preconnected B hc l γ)
  unfold canonicalCarrierInterior
  rw [← carrier_component_eq_componentIn B {γ} c p rfl]
  exact component_hull_eq_support B hc {γ} hConn (actualNonsimpleSupport B hc l γ hγ) c

include hc l in
/-- The original minimality characterization of the actual carrier can be
obligated independently of any choice of intrinsic completion. -/
theorem canonicalCarrierInterior_minimal (hγ : ¬ SimpleTrace B γ) :
    MinimalCarrierImage B γ (canonicalCarrierInterior B γ) := by
  let S := actualNonsimpleSupport B hc l γ hγ
  rw [canonicalCarrierInterior_eq_actual B hc l γ hγ]
  refine ⟨S.contains γ (Finset.mem_singleton_self γ), ?_⟩
  intro P hR hB hTrace
  exact S.minimal P hR hB (fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hTrace)

/-- The ambient primitive classes whose entire traces lie in the frontier. -/
def canonicalCarrierBoundarySet : Set B.curves.Primitive :=
  {a | B.curves.trace a ⊆ frontier (canonicalCarrierInterior B γ)}

/-- The finite ambient catalogue read from the projected hull frontier. -/
def canonicalCarrierBoundaryCatalogue : Finset B.curves.Primitive := by
  classical
  exact if h : (canonicalCarrierBoundarySet B γ).Finite then h.toFinset else ∅

private theorem canonicalCarrierBoundarySet_eq_normalized (hγ : ¬ SimpleTrace B γ) :
    canonicalCarrierBoundarySet B γ =
      ↑(boundaryCatalogue B (normalizedPiece B hc l (originalSupportingPieces B hc l)
        (nonsimpleCarrierImage B hc l γ hγ))) := by
  classical
  let SP := originalSupportingPieces B hc l
  let Y := nonsimpleCarrierImage B hc l γ hγ
  let Q := normalizedPiece B hc l SP Y
  let F := boundaryCatalogue B Q
  have hFront : frontier (canonicalCarrierInterior B γ) = carrier B F := by
    rw [canonicalCarrierInterior_eq_actual B hc l γ hγ]
    change frontier Y.val = carrier B F
    rw [← normalized_image B hc l SP Y]
    exact WP.V5.PreassignedCut.boundaryCatalogue_frontier B Q (normalizedRegion B hc l SP Y)
  ext a
  change B.curves.trace a ⊆ frontier (canonicalCarrierInterior B γ) ↔ a ∈ F
  rw [hFront]
  constructor
  · intro ha
    exact WP.V5.PreassignedCut.source_primitive_mem_cut B hc l F
      (boundaryCatalogue_simple B Q)
      (fun a ha b hb hab => boundaryCatalogue_disjoint B Q
        (normalizedBoundary B hc l SP Y) a b ha hb hab) a ha
  · intro ha p hp
    exact mem_iUnion₂.mpr ⟨a, ha, hp⟩

include hc l in
/-- The genuine hull frontier consists of exactly the ambient primitive
classes in the finite catalogue, tested by their whole traces. -/
theorem canonicalCarrierBoundaryCatalogue_mem (hγ : ¬ SimpleTrace B γ) (a : B.curves.Primitive) :
    a ∈ canonicalCarrierBoundaryCatalogue B γ ↔
      B.curves.trace a ⊆ frontier (canonicalCarrierInterior B γ) := by
  classical
  have hSet := canonicalCarrierBoundarySet_eq_normalized B hc l γ hγ
  have hFinite : (canonicalCarrierBoundarySet B γ).Finite := by
    rw [hSet]
    exact Finset.finite_toSet _
  rw [canonicalCarrierBoundaryCatalogue, dite_eq_left hFinite, Set.Finite.mem_toFinset] <;> rfl

/-- Each ambient boundary class, including a shared boundary class, is
identified with the very same original normalized primitive catalogue. -/
theorem canonicalCarrierBoundaryCatalogue_eq_normalized (hγ : ¬ SimpleTrace B γ) :
    canonicalCarrierBoundaryCatalogue B γ =
      boundaryCatalogue B (normalizedPiece B hc l (originalSupportingPieces B hc l)
        (nonsimpleCarrierImage B hc l γ hγ)) := by
  classical
  ext a
  rw [canonicalCarrierBoundaryCatalogue_mem B hc l γ hγ a]
  change a ∈ canonicalCarrierBoundarySet B γ ↔ _
  simp only [canonicalCarrierBoundarySet_eq_normalized B hc l γ hγ, Finset.mem_coe]

end WP.V5.Stage1.DisjointCarriers
