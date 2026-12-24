import Papers.WP.Proof.Topology.PlanarDiskRegion

noncomputable section
open Set Schoenflies
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Topology.PlanarDiskRegion

namespace WP.Topology.PlanarDiskBoundaryParameters

local notation "e" => WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph

def boundaryCoordinates {f : ClosedLoop ℂ} (D : DiskBoundedBy f) : LoopCircle ≃ₜ ↥(boundary D) :=
  D.circle.trans ((boundaryMap D).continuous.isClosedEmbedding
    (boundaryMap_injective D)).toIsEmbedding.toHomeomorph

@[simp] lemma boundaryCoordinates_coe {f : ClosedLoop ℂ} (D : DiskBoundedBy f) (z : LoopCircle) :
    (boundaryCoordinates D z).val = e (f.circleMap z) := by
  change e (D.map _) = e (f.circleMap z)
  exact congrArg e (D.boundary z)

def normalizedCoordinates {f : ClosedLoop ℂ} (D : DiskBoundedBy f) (F : Plane ≃ₜ Plane)
    {S : Set Plane} (hS : F '' boundary D = S) : LoopCircle ≃ₜ S :=
  (boundaryCoordinates D).trans ((F.image (boundary D)).trans (Homeomorph.setCongr hS))

@[simp] lemma normalizedCoordinates_coe {f : ClosedLoop ℂ} (D : DiskBoundedBy f) (F : Plane ≃ₜ Plane)
    {S : Set Plane} (hS : F '' boundary D = S) (z : LoopCircle) :
    (normalizedCoordinates D F hS z).val = F (e (f.circleMap z)) := by
  change F ((boundaryCoordinates D z).val) = _
  rw [boundaryCoordinates_coe]

end WP.Topology.PlanarDiskBoundaryParameters
