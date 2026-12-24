import Papers.WP.Proof.Local.GenuineCutModuli.ActualInteriorMarkedOrbitUnique
import Papers.WP.Proof.Critical.PantsClusterEmbedding

/-! Pointwise equality of the labelled trace deletions on the actual glued open piece. -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false


open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource

universe u v w
open WP.V5.Local.CoreCover WP.V5.GenuineChildCut
open WP.V5.Local.Statements

open WP.Critical.PantsCluster
open private marked_axis_in_core from Papers.WP.Proof.Local.BorderedSource.PrimitiveCoordinates

variable {B : BorderedGeometry.{u, v}} {Γ : SurfaceGroup}

theorem coordinate_interior_iff
    (C : CoreCoordinateRealization B.surface Γ) {x : ℍ} (hx : x ∈ coreDomain Γ.val.group) :
    C.point ⟨projection Γ x, ⟨x, hx, rfl⟩⟩ ∈ intrinsicInterior B ↔
      x ∈ interior (coreDomain Γ.val.group) := by
  rw [C.point_projection x hx]
  let F := (IsometryEquiv.constSMul C.coordinate : ℍ ≃ᵢ ℍ).toHomeomorph
  have he : interior B.surface.domain = F '' interior (coreDomain Γ.val.group) := by
    rw [F.image_interior,C.domain_eq]
    rfl
  constructor
  · rintro ⟨z,hz,heq⟩
    obtain ⟨d,hd⟩ := (B.surface.fibers z (interior_subset hz) _
      (show C.coordinate • x ∈ B.surface.domain by rw [C.domain_eq]; exact ⟨_,hx,rfl⟩)).mp heq
    have h : F x ∈ interior B.surface.domain := by
      rw [← deck_image_interior_domain B.surface d]
      exact ⟨z,hz,hd⟩
    rwa [he, F.injective.mem_set_image] at h
  · intro h
    exact ⟨_,he.symm ▸ mem_image_of_mem F h,rfl⟩

theorem placed_interior_trace_iff
    (Q : IntrinsicPiece B) (C : CoreCoordinateRealization Q.model.surface Γ)
    (q : PSL2)
    (hp : ∀ (x : ℍ) (hx : x ∈ coreDomain Γ.val.group),
      Q.point (C.point ⟨projection Γ x, ⟨x, hx, rfl⟩⟩) = B.surface.project (q • x))
    (γ : Q.model.curves.Primitive) (hi : Q.model.curves.trace γ ⊆ intrinsicInterior Q.model)
    {x : ℍ} (hx : x ∈ interior (coreDomain Γ.val.group)) :
    B.surface.project (q • x) ∈ B.curves.trace (Q.primitiveProjection γ) ↔
      projection Γ x ∈ pslAxisTrace Γ
        (C.markedAxisEquiv.symm (Q.model.curves.representative γ)) := by
  let b := C.markedAxisEquiv.symm (Q.model.curves.representative γ)
  have ht : Q.model.curves.trace γ = C.point '' range (markedAxisCorePoint b) := by
    have h := (C.marked_axis_class_length_trace Q.model.curves b).2
    unfold b at h
    rwa [C.markedAxisEquiv.apply_symm_apply, Q.model.curves.class_representative] at h
  let y : CorePoint Γ := ⟨projection Γ x, ⟨x,interior_subset hx,rfl⟩⟩
  have hy : C.point y ∈ intrinsicInterior Q.model :=
    (coordinate_interior_iff C (interior_subset hx)).mpr hx
  rw [intrinsicPiece_trace_projection, ← hp x (interior_subset hx)]
  constructor
  · rintro ⟨z,hz,he⟩
    have h : z = C.point y := Q.interior_injective (hi hz) hy he
    rw [h,ht] at hz
    obtain ⟨_,⟨t,rfl⟩,ht'⟩ := hz
    exact ⟨_,mem_range_self t,congrArg Subtype.val (C.point.injective ht')⟩
  · rintro ⟨_,⟨t,rfl⟩,ht'⟩
    have hh : markedAxisCorePoint b t = y := Subtype.ext ht'
    refine ⟨C.point y,?_,rfl⟩
    rw [ht]
    exact ⟨_,mem_range_self t,congrArg C.point hh⟩

end WP.V5.Local.BorderedSource
