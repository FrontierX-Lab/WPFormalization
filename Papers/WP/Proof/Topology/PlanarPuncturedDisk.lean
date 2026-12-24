import Papers.WP.Proof.Topology.PlanarDiskHomeomorph
import Papers.WP.Proof.Topology.PlanarPolarCylinder
import Papers.WP.Proof.External.PlanarRegionGeometry

noncomputable section
open Metric Set
open WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry
open WP.External.PlanarRegionGeometry

namespace WP.Topology.PuncturedDisk

lemma circleMap_mem_trace (f : ClosedLoop ℂ) (z : LoopCircle) : f.circleMap z ∈ f.trace := by
  induction z using Quot.ind with
  | _ t => exact ⟨t, rfl⟩

lemma disk_norm_le (z : ClosedDisk) : ‖z.val‖ ≤ 1 := by
  simpa only [ClosedDisk, mem_closedBall, dist_zero_right] using z.property

lemma disk_interior_iff {f : ClosedLoop ℂ} (D : DiskBoundedBy f) (z : ClosedDisk) :
    D.map z ∈ interior (Set.range D.map) ↔ ‖z.val‖ < 1 := by
  constructor
  · intro hi
    by_contra hn
    have hz : ‖z.val‖ = 1 := le_antisymm (disk_norm_le z) (le_of_not_gt hn)
    let u : sphere (0 : ℂ) 1 := ⟨z.val, by simpa only [mem_sphere, dist_zero_right] using hz⟩
    let w := D.circle.symm u
    have he : (⟨(D.circle w).val, le_of_eq (D.circle w).property⟩ : ClosedDisk) = z := by
      apply Subtype.ext
      exact congrArg (fun a : sphere (0 : ℂ) 1 => a.val) (D.circle.apply_symm_apply u)
    have hb := D.boundary w
    rw [he] at hb
    have htrace : D.map z ∈ f.trace := hb.symm ▸ circleMap_mem_trace f w
    rw [← D.frontier_eq] at htrace
    exact htrace.2 hi
  · intro hz
    have hsub : D.map '' {w : ClosedDisk | dist w.val 0 < 1} ⊆
        interior (Set.range D.map) :=
      interior_maximal (image_subset_range _ _) D.inner_open
    apply hsub
    exact ⟨z, by simpa only [Set.mem_ofPred_eq, dist_zero_right] using hz, rfl⟩

def diskImageHomeomorph {f : ClosedLoop ℂ} (D : DiskBoundedBy f) :
    ClosedDisk ≃ₜ Set.range D.map := D.embedding.toHomeomorph

@[simp] lemma diskImageHomeomorph_coe {f : ClosedLoop ℂ} (D : DiskBoundedBy f)
    (z : ClosedDisk) : (diskImageHomeomorph D z).val = D.map z := rfl

def diskPreimage {f : ClosedLoop ℂ} (D : DiskBoundedBy f) (p : ℂ)
    (hp : p ∈ interior (Set.range D.map)) : ClosedDisk :=
  (diskImageHomeomorph D).symm ⟨p, interior_subset hp⟩

@[simp] lemma map_diskPreimage {f : ClosedLoop ℂ} (D : DiskBoundedBy f) (p : ℂ)
    (hp : p ∈ interior (Set.range D.map)) : D.map (diskPreimage D p hp) = p :=
  congrArg Subtype.val ((diskImageHomeomorph D).apply_symm_apply ⟨p, interior_subset hp⟩)

lemma diskPreimage_norm_lt {f : ClosedLoop ℂ} (D : DiskBoundedBy f) (p : ℂ)
    (hp : p ∈ interior (Set.range D.map)) : ‖(diskPreimage D p hp).val‖ < 1 := by
  apply (disk_interior_iff D _).mp
  simpa only [map_diskPreimage] using hp

def puncturedImageHomeomorph {f : ClosedLoop ℂ} (D : DiskBoundedBy f) (q : ClosedDisk) :
    {z : ℂ // ‖z‖ ≤ 1 ∧ z ≠ q.val} ≃ₜ
      {z : ℂ // z ∈ Set.range D.map ∧ z ≠ D.map q} where
  toFun z := ⟨D.map ⟨z.val, by simpa only [ClosedDisk, mem_closedBall, dist_zero_right] using z.property.1⟩,
    ⟨⟨_, rfl⟩, fun he => z.property.2 (congrArg Subtype.val (D.embedding.injective he))⟩⟩
  invFun z :=
    let w := (diskImageHomeomorph D).symm ⟨z.val, z.property.1⟩
    ⟨w.val, disk_norm_le w, fun he => z.property.2 (by
      have hw : D.map w = z.val :=
        congrArg Subtype.val ((diskImageHomeomorph D).apply_symm_apply ⟨z.val, z.property.1⟩)
      rw [← hw]
      exact congrArg D.map (Subtype.ext he))⟩
  left_inv z := by
    apply Subtype.ext
    change ((diskImageHomeomorph D).symm (diskImageHomeomorph D _)).val = _
    rw [Homeomorph.symm_apply_apply]
  right_inv z := by
    apply Subtype.ext
    exact congrArg (fun a : Set.range D.map => a.val)
      ((diskImageHomeomorph D).apply_symm_apply ⟨z.val, z.property.1⟩)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact D.map.continuous.comp (continuous_subtype_val.subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp ((diskImageHomeomorph D).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))

@[simp] theorem puncturedImageHomeomorph_coe {f : ClosedLoop ℂ} (D : DiskBoundedBy f)
    (q : ClosedDisk) (z : {z : ℂ // ‖z‖ ≤ 1 ∧ z ≠ q.val}) :
    (puncturedImageHomeomorph D q z).val =
      D.map ⟨z.val, by simpa only [ClosedDisk, mem_closedBall, dist_zero_right] using z.property.1⟩ := rfl


def coordinatesAt {f : ClosedLoop ℂ} (D : DiskBoundedBy f)
    (q : ClosedDisk) (hq : ‖q.val‖ < 1) :
    (LoopCircle × Ici (0 : ℝ)) ≃ₜ
      {z : ℂ // z ∈ Set.range D.map ∧ z ≠ D.map q} :=
  (((D.circle.trans (MovePuncture.sphereHomeomorph q.val hq)).prodCongr
      (Homeomorph.refl (Ici (0 : ℝ)))).trans
    PlanarPolarCylinder.polarCylinder).trans
    ((MovePuncture.puncturedHomeomorph q.val hq).symm.trans
      (puncturedImageHomeomorph D q))

lemma coordinatesAt_boundary {f : ClosedLoop ℂ} (D : DiskBoundedBy f)
    (q : ClosedDisk) (hq : ‖q.val‖ < 1) (z : LoopCircle) :
    (coordinatesAt D q hq (z, ⟨0, by simp⟩)).val = f.circleMap z := by
  change D.map _ = _
  rw [← D.boundary z]
  congr 1
  apply Subtype.ext
  change (MovePuncture.movePuncture q.val hq).symm
    (PlanarPolarCylinder.polarCylinder
      (MovePuncture.sphereHomeomorph q.val hq (D.circle z), ⟨0, by simp⟩)).val = _
  rw [PlanarPolarCylinder.polarCylinder_boundary, MovePuncture.sphereHomeomorph_coe,
    Homeomorph.symm_apply_apply]

lemma coordinatesAt_interior_iff {f : ClosedLoop ℂ} (D : DiskBoundedBy f)
    (q : ClosedDisk) (hq : ‖q.val‖ < 1) (z : LoopCircle) (t : Ici (0 : ℝ)) :
    (coordinatesAt D q hq (z,t)).val ∈ interior (Set.range D.map) ↔ 0 < t.val := by
  change D.map _ ∈ interior (Set.range D.map) ↔ _
  rw [disk_interior_iff]
  change ‖(MovePuncture.movePuncture q.val hq).symm
    (PlanarPolarCylinder.polarCylinder
      (MovePuncture.sphereHomeomorph q.val hq (D.circle z), t)).val‖ < 1 ↔ _
  rw [← MovePuncture.movePuncture_norm_lt_iff q.val hq,
    Homeomorph.apply_symm_apply, PlanarPolarCylinder.polarCylinder_interior_iff]

def coordinatesForPoint {f : ClosedLoop ℂ} (D : DiskBoundedBy f)
    (q : ClosedDisk) (hq : ‖q.val‖ < 1) : PuncturedDiskCoordinates D (D.map q) where
  coordinates := coordinatesAt D q hq
  boundary := coordinatesAt_boundary D q hq
  inner_range := by
    ext z
    constructor
    · rintro ⟨⟨u,t⟩, ht, rfl⟩
      exact (coordinatesAt_interior_iff D q hq u t).mpr ht
    · intro hz
      obtain ⟨⟨u,t⟩, rfl⟩ := (coordinatesAt D q hq).surjective z
      exact ⟨(u,t), (coordinatesAt_interior_iff D q hq u t).mp hz, rfl⟩

theorem punctured_disk {f : ClosedLoop ℂ} (D : DiskBoundedBy f) (p : ℂ)
    (hp : p ∈ interior (Set.range D.map)) : Nonempty (PuncturedDiskCoordinates D p) := by
  have h := coordinatesForPoint D (diskPreimage D p hp) (diskPreimage_norm_lt D p hp)
  simpa only [map_diskPreimage] using (show Nonempty _ from ⟨h⟩)


end WP.Topology.PuncturedDisk
