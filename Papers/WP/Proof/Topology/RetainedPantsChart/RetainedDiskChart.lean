import Papers.WP.Proof.Topology.RetainedPantsChart.RetainedSphereHomeomorph
import Papers.WP.Proof.Topology.RetainedPantsChart.SphereDiskChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Function Topology

namespace WP.Topology.RetainedPantsChart
open WP.Topology.CanonicalOrientableBoundary
open WP.External.PantsCluster
open WP.V5.Spectral.NativePantsBoundaryProof

private def diskMarksRemoved (a b : ℂ) : Set ClosedPantsDisk := {z | z.val ≠ a ∧ z.val ≠ b}

private def flattenDiskMarksRemoved (a b : ℂ) :
    diskMarksRemoved a b ≃ₜ DiskWithMarksRemoved a b where
  toFun z := ⟨z.val.val,mem_closedBall_zero_iff.mp z.val.property,z.property⟩
  invFun z := ⟨⟨z.val,mem_closedBall_zero_iff.mpr z.property.1⟩,z.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private def nextRegionPoint (j : Fin 3) : retainedSphereRegion j :=
  ⟨originalCapCenter (nextBoundary j),interior_subset (originalCapCenter_mem_region_interior (nextBoundary_ne j))⟩

private def lastRegionPoint (j : Fin 3) : retainedSphereRegion j :=
  ⟨originalCapCenter (lastBoundary j),interior_subset (originalCapCenter_mem_region_interior (lastBoundary_ne j))⟩

private theorem chart_norm_lt_one (j : Fin 3) (e : retainedSphereRegion j ≃ₜ ClosedPantsDisk)
    (he : ∀ p, p.val ∈ capBoundary j ↔ ‖(e p).val‖ = 1)
    {p : retainedSphereRegion j} (hp : p.val ∈ interior (retainedSphereRegion j)) :
    ‖(e p).val‖ < 1 := by
  apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp (e p).property)
  intro hn
  have hf := (he p).mpr hn
  rw [← frontier_retainedSphereRegion, frontier] at hf
  exact hf.2 hp

private theorem subtype_chart_marks (j : Fin 3) (e : retainedSphereRegion j ≃ₜ ClosedPantsDisk)
    (z : retainedSphereRegion j) :
    z ∈ puncturedRegionSet j ↔
      e z ∈ diskMarksRemoved (e (nextRegionPoint j)).val (e (lastRegionPoint j)).val := by
  change (z.val ≠ (nextRegionPoint j).val ∧ z.val ≠ (lastRegionPoint j).val) ↔
    ((e z).val ≠ (e (nextRegionPoint j)).val ∧ (e z).val ≠ (e (lastRegionPoint j)).val)
  have h (p : retainedSphereRegion j) : z.val = p.val ↔ (e z).val = (e p).val := by
    rw [Subtype.val_injective.eq_iff, Subtype.val_injective.eq_iff, e.injective.eq_iff]
  exact and_congr (not_congr (h _)) (not_congr (h _))

/-- The actual complementary capped region with its two non-retained centers removed. -/
theorem exists_punctured_region_disk_chart (j : Fin 3) :
    ∃ e : puncturedRegionSet j ≃ₜ TwicePuncturedDisk,
      ∀ p, p.val.val ∈ capBoundary j ↔ ‖(e p).val‖ = 1 := by
  obtain ⟨d,hd⟩ := exists_sphere_region_disk_chart j
  let a := (d (nextRegionPoint j)).val
  let b := (d (lastRegionPoint j)).val
  have ha : ‖a‖ < 1 := chart_norm_lt_one j d hd (originalCapCenter_mem_region_interior (nextBoundary_ne j))
  have hb : ‖b‖ < 1 := chart_norm_lt_one j d hd (originalCapCenter_mem_region_interior (lastBoundary_ne j))
  have hab : a ≠ b := by
    intro h
    exact otherBoundaries_ne j (originalCapCenter_injective
      (congrArg Subtype.val (d.injective (Subtype.ext h))))
  obtain ⟨f,hf⟩ := exists_puncture_normalization a b ha hb hab
  let e := ((d.subtype (subtype_chart_marks j d)).trans (flattenDiskMarksRemoved a b)).trans f
  refine ⟨e,fun p => ?_⟩
  exact (hd p.val).trans (hf (((d.subtype (subtype_chart_marks j d)).trans (flattenDiskMarksRemoved a b)) p))

/-- For every designated component of the original model, the retained space has
the literal twice-punctured disk chart with exactly the original boundary. -/
theorem exists_retained_pants_disk_chart (physical : StandardPantsBoundaryComponent) :
    ∃ e : RetainedPants physical ≃ₜ TwicePuncturedDisk,
      ∀ p, p.val ∈ StandardPantsBoundary ↔ ‖(e p).val‖ = 1 := by
  let j := freeComponentIndex physical
  let s := Homeomorph.setCongr (retainedPantsSet_eq_compl_removedFreeCircles physical)
  let t := s.trans (retainedSphereHomeomorph j)
  obtain ⟨d,hd⟩ := exists_punctured_region_disk_chart j
  exact ⟨t.trans d,fun p => (retainedSphereHomeomorph_boundary j (s p)).trans (hd (t p))⟩

end WP.Topology.RetainedPantsChart
