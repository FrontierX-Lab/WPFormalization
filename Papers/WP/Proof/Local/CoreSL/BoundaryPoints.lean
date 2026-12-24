import Papers.WP.Proof.Local.CoreSL.Quotient
import Papers.WP.Proof.Geometry.ActualConvexBoundaryPrimitiveClasses

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreSL
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

/-- The literal physical SL boundary, in the complete subgroup quotient. -/
abbrev PhysicalBoundary (Delta : Subgroup SL(2,ℝ)) (C : Set ℍ) :=
  ↥(OrbitSurface.projection Delta '' _root_.frontier C)

variable (Delta : Subgroup SL(2,ℝ))
  (C : Set ℍ) (hInv : Invariant Delta C) (hc : IsClosed C)

include hInv in
lemma boundary_point_frontier (p : boundary Delta C) :
    p.val.val ∈ OrbitSurface.projection Delta '' _root_.frontier C := by
  obtain ⟨z,hz,he⟩ := p.val.property
  refine ⟨z,?_,he⟩
  rw [←preimage_frontier Delta C hInv]
  change OrbitSurface.projection Delta z ∈ _root_.frontier (imageDomain Delta C)
  rw [he]
  exact p.property

include hc in
lemma physicalBoundary_in_domain (p : PhysicalBoundary Delta C) : p.val ∈ imageDomain Delta C := by
  obtain ⟨z,hz,he⟩ := p.property
  exact ⟨z,hc.frontier_subset hz,he⟩

include hInv in
lemma physicalBoundary_frontier (p : PhysicalBoundary Delta C) :
    p.val ∈ _root_.frontier (imageDomain Delta C) := by
  obtain ⟨z,hz,he⟩ := p.property
  rw [←he]
  change z ∈ OrbitSurface.projection Delta ⁻¹' _root_.frontier (imageDomain Delta C)
  rwa [preimage_frontier Delta C hInv]

/-- Flattening the restricted-domain boundary retains the same literal orbit
point and its subspace topology. No metric orientation is inferred. -/
def boundaryPhysicalHomeomorph : boundary Delta C ≃ₜ PhysicalBoundary Delta C where
  toFun p := ⟨p.val.val,boundary_point_frontier Delta C hInv p⟩
  invFun p := ⟨⟨p.val,physicalBoundary_in_domain Delta C hc p⟩,
    physicalBoundary_frontier Delta C hInv p⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv p := by apply Subtype.ext; rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

end WP.V5.Local.CoreSL
