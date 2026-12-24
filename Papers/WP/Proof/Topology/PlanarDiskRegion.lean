import Papers.WP.Proof.Topology.PlanarPuncturedDisk
import Papers.WP.Proof.Topology.PlanarJordanBridge
import Vendor.PlanarJordan.Schoenflies.JordanClosed

noncomputable section
open Metric Set
open WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry
open WP.Topology.PuncturedDisk

namespace WP.Topology.PlanarDiskRegion

local notation "e" => WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph

def boundaryMap {f : ClosedLoop ℂ} (D : DiskBoundedBy f) :
    C(sphere (0 : ℂ) 1, Schoenflies.Plane) where
  toFun z := e (D.map ⟨z.val, le_of_eq z.property⟩)
  continuous_toFun := (e).continuous.comp
    (D.map.continuous.comp (continuous_subtype_val.subtype_mk _))

def diskImage {f : ClosedLoop ℂ} (D : DiskBoundedBy f) : Set Schoenflies.Plane :=
  e '' Set.range D.map

def diskInterior {f : ClosedLoop ℂ} (D : DiskBoundedBy f) : Set Schoenflies.Plane :=
  interior (diskImage D)

def boundary {f : ClosedLoop ℂ} (D : DiskBoundedBy f) : Set Schoenflies.Plane :=
  Set.range (boundaryMap D)

lemma boundaryMap_injective {f : ClosedLoop ℂ} (D : DiskBoundedBy f) :
    Function.Injective (boundaryMap D) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : ClosedDisk => z.val) (D.embedding.injective ((e).injective h))

lemma isJordanCurve_boundary {f : ClosedLoop ℂ} (D : DiskBoundedBy f) :
    Schoenflies.IsJordanCurve (boundary D) :=
  PlanarJordanBridge.isJordanCurve_range (boundaryMap D) (boundaryMap_injective D)

lemma boundary_eq_image_trace {f : ClosedLoop ℂ} (D : DiskBoundedBy f) :
    boundary D = e '' f.trace := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨f.circleMap (D.circle.symm z), circleMap_mem_trace f _, ?_⟩
    change e (f.circleMap (D.circle.symm z)) = e (D.map _)
    rw [← D.boundary, Homeomorph.apply_symm_apply]
  · rintro ⟨x,⟨t,rfl⟩,rfl⟩
    let z : LoopCircle := Quot.mk loopCircleEndpoint t
    refine ⟨D.circle z, ?_⟩
    change e (D.map _) = e (f.map t)
    rw [D.boundary]
    rfl

lemma frontier_diskImage {f : ClosedLoop ℂ} (D : DiskBoundedBy f) :
    frontier (diskImage D) = boundary D := by
  rw [diskImage, ← (e).image_frontier, D.frontier_eq, boundary_eq_image_trace]

lemma mem_diskInterior_iff {f : ClosedLoop ℂ} (D : DiskBoundedBy f) (z : ClosedDisk) :
    e (D.map z) ∈ diskInterior D ↔ ‖z.val‖ < 1 := by
  rw [diskInterior, diskImage, ← (e).image_interior]
  rw [(e).injective.mem_set_image]
  exact disk_interior_iff D z

def innerMap {f : ClosedLoop ℂ} (D : DiskBoundedBy f) :
    C(ball (0 : ℂ) 1, Schoenflies.Plane) where
  toFun z := e (D.map ⟨z.val, (mem_ball.mp z.property).le⟩)
  continuous_toFun := (e).continuous.comp
    (D.map.continuous.comp (continuous_subtype_val.subtype_mk _))

lemma innerMap_range {f : ClosedLoop ℂ} (D : DiskBoundedBy f) :
    Set.range (innerMap D) = diskInterior D := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    apply (mem_diskInterior_iff D _).mpr
    simpa only [mem_ball, dist_zero_right] using z.property
  · intro hy
    obtain ⟨x,⟨z,rfl⟩,rfl⟩ := interior_subset hy
    have hz := (mem_diskInterior_iff D z).mp hy
    exact ⟨⟨z.val, by simpa only [mem_ball, dist_zero_right] using hz⟩, rfl⟩

lemma isPreconnected_diskInterior {f : ClosedLoop ℂ} (D : DiskBoundedBy f) :
    IsPreconnected (diskInterior D) := by
  haveI : PreconnectedSpace (ball (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) 1).isPreconnected
  rw [← innerMap_range]
  exact isPreconnected_range (innerMap D).continuous

lemma diskInterior_nonempty {f : ClosedLoop ℂ} (D : DiskBoundedBy f) :
    (diskInterior D).Nonempty := by
  refine ⟨e (D.map ⟨0,by simp [ClosedDisk]⟩), ?_⟩
  exact (mem_diskInterior_iff D _).mpr (by simp)

lemma isCompact_diskImage {f : ClosedLoop ℂ} (D : DiskBoundedBy f) :
    IsCompact (diskImage D) := by
  haveI : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  exact (isCompact_range D.map.continuous).image (e).continuous

lemma diskInterior_eq_inside {f : ClosedLoop ℂ} (D : DiskBoundedBy f) :
    diskInterior D = Schoenflies.inside (boundary D) := by
  have hsep := Schoenflies.jordan_curve_theorem (isJordanCurve_boundary D)
  obtain ⟨x,hx⟩ := diskInterior_nonempty D
  have hsub : diskInterior D ⊆ (boundary D)ᶜ := by
    intro y hy hybd
    rw [← frontier_diskImage] at hybd
    exact hybd.2 hy
  have hfr : frontier (diskInterior D) ∩ (boundary D)ᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hy,hynot⟩
    apply hynot
    rw [← frontier_diskImage]
    exact frontier_interior_subset hy
  have hcomp := Schoenflies.Plane.connectedComponentIn_eq_of_frontier_disjoint
    (show IsOpen (diskInterior D) from isOpen_interior) (isPreconnected_diskInterior D)
    hsub hfr hx
  have hin : x ∈ Schoenflies.inside (boundary D) := by
    refine ⟨hsub hx, ?_⟩
    rw [hcomp]
    exact (isCompact_diskImage D).isBounded.subset interior_subset
  exact hcomp.symm.trans (hsep.connectedComponentIn_eq_inside hin)

lemma diskImage_eq_boundary_union_inside {f : ClosedLoop ℂ} (D : DiskBoundedBy f) :
    diskImage D = boundary D ∪ Schoenflies.inside (boundary D) := by
  rw [← diskInterior_eq_inside, ← frontier_diskImage, diskInterior,
    union_comm, ← closure_eq_interior_union_frontier, (isCompact_diskImage D).isClosed.closure_eq]

end WP.Topology.PlanarDiskRegion
