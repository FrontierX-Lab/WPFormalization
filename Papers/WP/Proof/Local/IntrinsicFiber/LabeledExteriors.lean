import Papers.WP.Proof.Local.CoreMarking.Boundary
import Papers.WP.Proof.Local.FunnelMover.WallExteriorProjection
import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Surgery
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete
import Papers.WP.Proof.Geometry.ActualCutNeighborhood.BoundaryOrbit
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Catalogue

/-! The original formal boundary labels index the exact exterior components
of the same complete group, retaining self-paired ambient boundary germs. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.IntrinsicFiber

open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.FunnelMover WP.V5.Local.FunnelConfinement
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

variable (Γ : Representation.SurfaceGroup) (l : SL2Lift (Representation.Deck Γ))
  {k : ℕ} (β : BoundarySystem Γ k) (C : Set ℍ) (hCore : C = CoreCover.coreDomain Γ.val.group)

local notation "K" => l.group
local notation "π" => OrbitSurface.projection K

/-- The actual supporting line of each labeled primitive boundary. -/
def labeledWall (i : Fin k) : BoundaryWall C := by
  refine ⟨range (β.axis i).axis, ?_⟩
  obtain ⟨P, hP⟩ := WP.V5.Stage1.FirstExteriorArc.exists_frame_range
    (β.axis i).axis (β.axis i).isometry
  exact ⟨P, hP.symm, hCore.symm ▸ β.frontier i⟩

@[simp] theorem labeledWall_val (i : Fin k) :
    (labeledWall Γ β C hCore i).val = range (β.axis i).axis := rfl

variable (o : ℍ) (ho : o ∈ interior C)

def labeledExterior (i : Fin k) : Set (OrbitSurface K) :=
  π '' wallOutside C o ho (labeledWall Γ β C hCore i)

theorem labeledExterior_isOpen (i : Fin k) :
    IsOpen (labeledExterior Γ l β C hCore o ho i) := by
  apply (OrbitSurface.isOpenQuotientMap_projection K).isOpenMap
  exact isOpen_lt (UpperHalfPlane.continuous_re.comp (continuous_const_smul _)) continuous_const

/-- All and only the original exterior points occur in the finite boundary
catalogue. The proof uses the same orbit group on each chart. -/
theorem labeledExterior_cover (hInv : Invariant K C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C) :
    (⋃ i : Fin k, labeledExterior Γ l β C hCore o ho i) = (imageDomain K C)ᶜ := by
  apply Subset.antisymm
  · rintro p hp
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hp
    have hxC := Set.disjoint_left.mp
      (wallOutside_disjoint_domain C hconv o ho (labeledWall Γ β C hCore i)) hx
    change x ∉ π ⁻¹' imageDomain K C
    rwa [preimage_imageDomain _ _ hInv]
  · intro p hp
    obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective K p
    have hxC : x ∉ C := fun hx => hp ⟨x, hx, rfl⟩
    obtain ⟨W, hxW, _⟩ := exists_root_component_wall C hc hconv hgeo o ho x hxC
    obtain ⟨P, hP, hW⟩ := W.property
    let w := Axial.conjugateAxis P 0
    have hw : w ∈ W.val := hP ▸ mem_range_self 0
    have hf : w ∈ frontier (CoreCover.coreDomain Γ.val.group) := hCore ▸ hW hw
    let q : CoreBoundary Γ := ⟨Representation.projection Γ w, w, hf, rfl⟩
    obtain ⟨i, hq⟩ := β.trace_cover q
    obtain ⟨y, hy, hEq⟩ := hq
    have he : π w = π y := by
      apply (WP.V5.Task2.CriticalMoving.Joint.liftForward_bijective Γ l).1
      exact hEq.symm
    have hOut := wallOutside_image_eq_of_wall_collision K C hInv hc hconv hgeo o ho
      W (labeledWall Γ β C hCore i) hw hy he
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change π x ∈ π '' wallOutside C o ho (labeledWall Γ β C hCore i)
    rw [← hOut]
    exact mem_image_of_mem π hxW

/-- A collision of exterior images forces equality of the original boundary
components and hence equality of their labels. -/
theorem labeledExterior_pairwise_disjoint (hInv : Invariant K C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C) :
    Pairwise (fun i j => Disjoint (labeledExterior Γ l β C hCore o ho i)
      (labeledExterior Γ l β C hCore o ho j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have hWall := wall_image_eq_of_exterior_collision K C hInv hc hconv hgeo o ho
    (labeledWall Γ β C hCore i) (labeledWall Γ β C hCore j) hx hy he.symm
  let qi := boundaryPoint Γ (β.axis i) (β.frontier i)
  have hq : π ((β.axis i).axis 0) ∈ π '' (labeledWall Γ β C hCore j).val :=
    hWall ▸ mem_image_of_mem π (by rw [labeledWall_val]; exact mem_range_self 0)
  obtain ⟨w, hw, hEq⟩ := hq
  have hTrace : qi.val ∈ pslAxisTrace Γ (β.axis j) :=
    ⟨w, hw, congrArg (WP.V5.Task2.CriticalMoving.Joint.liftForward Γ l) hEq⟩
  exact hij (β.components.1 ((β.trace_component j qi).mp hTrace))

include β hCore in
/-- The complete quotient has compact actual boundary, derived from the
same finite catalogue of primitive periodic traces. -/
theorem labeled_boundary_compact [DiscreteTopology K] [IsCancelSMul K ℍ]
    (hInv : Invariant K C) (hc : IsClosed C) : IsCompact (boundary K C) := by
  have hFront : Representation.projection Γ '' frontier C =
      ⋃ i : Fin k, pslAxisTrace Γ (β.axis i) := by
    apply Subset.antisymm
    · rintro q ⟨x, hx, rfl⟩
      let p : CoreBoundary Γ := ⟨Representation.projection Γ x, x, hCore ▸ hx, rfl⟩
      obtain ⟨i, hi⟩ := β.trace_cover p
      exact mem_iUnion.mpr ⟨i, hi⟩
    · intro q hq
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hq
      exact ⟨x, hCore.symm ▸ β.frontier i hx, rfl⟩
  have hCompact : IsCompact (Representation.projection Γ '' frontier C) := by
    rw [hFront]
    exact isCompact_iUnion fun i =>
      WP.V5.Stage1.CutNeighborhood.primitive_boundary_trace_compact Γ (β.axis i)
  let E := WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph Γ l
  have he : E.symm '' (Representation.projection Γ '' frontier C) = π '' frontier C := by
    rw [image_image]
    congr 1
    funext x
    apply E.injective
    exact E.apply_symm_apply (Representation.projection Γ x)
  have h := hCompact.image E.symm.continuous
  rw [he] at h
  exact WP.V5.Stage1.CompactCoreBoundary.boundary_compact_of_projected_frontier K C hInv hc h

end WP.V5.Local.IntrinsicFiber
