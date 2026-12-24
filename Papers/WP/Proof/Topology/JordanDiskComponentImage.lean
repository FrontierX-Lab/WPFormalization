import Papers.WP.Proof.Topology.PlanarJordanBridge
import Vendor.PlanarJordan.Schoenflies.JordanClosed
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocalAtTarget

/-!
# The actual interior image of a disk map with a Jordan boundary

The hypotheses are ordinary continuity, local homeomorphism in the interior,
and the genuine boundary condition. Properness and covering are consequences
of the compact closed disk, rather than extra inputs.
-/

noncomputable section
open Set Metric Topology Schoenflies

namespace WP.Topology.JordanDisk

/-- The genuine complex closed unit disk. -/
abbrev ClosedDisk := closedBall (0 : ℂ) 1

/-- Its genuine open interior, considered inside the compactification. -/
def diskInterior : Set ClosedDisk := {z | ‖(z : ℂ)‖ < 1}

lemma isOpen_diskInterior : IsOpen diskInterior :=
  isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const

/-- Boundary points are the actual unit sphere, not a separate abstract boundary. -/
def boundaryInclusion (z : sphere (0 : ℂ) 1) : ClosedDisk :=
  ⟨z, by simpa only [mem_closedBall, dist_zero_right] using z.property.le⟩

lemma continuous_boundaryInclusion : Continuous boundaryInclusion := by
  unfold boundaryInclusion
  fun_prop

variable {C : Set Plane} (F : C(ClosedDisk, Plane))
  (hlocal : IsLocalHomeomorphOn F diskInterior)
  (hboundary : ∀ z : sphere (0 : ℂ) 1, F (boundaryInclusion z) ∈ C)

include hboundary in
lemma preimage_subset_diskInterior {Ω : Set Plane} (hΩ : Ω ⊆ Cᶜ) :
    F ⁻¹' Ω ⊆ diskInterior := by
  intro z hz
  have hzle : ‖(z : ℂ)‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using z.property
  by_contra hn
  have heq : ‖(z : ℂ)‖ = 1 := le_antisymm hzle (not_lt.mp hn)
  have hsphere : (z : ℂ) ∈ sphere (0 : ℂ) 1 := by
    simpa only [mem_sphere, dist_zero_right] using heq
  exact hΩ hz (hboundary ⟨z, hsphere⟩)

/-- Properness survives the real preimage restriction to any target subset. -/
lemma componentRestriction_proper (Ω : Set Plane) :
    IsProperMap (Ω.restrictPreimage F) :=
  F.continuous.isProperMap.restrictPreimage Ω

include hlocal hboundary

/-- Off the actual boundary, compactness and local charts give a covering. -/
lemma component_covering {Ω : Set Plane} (hΩ : Ω ⊆ Cᶜ) :
    IsCoveringMapOn F Ω :=
  .of_isLocalHomeomorphOn F.continuous
    (hlocal.mono (preimage_subset_diskInterior F hboundary hΩ))

/-- The restricted image is genuinely clopen, without a surjectivity assumption. -/
lemma componentRange_isClopen {Ω : Set Plane} (hΩ : Ω ⊆ Cᶜ) :
    IsClopen (range (Ω.restrictPreimage F)) := by
  have hc := (component_covering F hlocal hboundary hΩ).isCoveringMap_restrictPreimage
  refine ⟨(componentRestriction_proper F Ω).isClosed_range, ?_⟩
  simpa only [image_univ] using hc.isLocalHomeomorph.isOpenMap univ isOpen_univ

lemma outside_restricted_range_empty (hC : IsJordanCurve C) :
    range ((outside C).restrictPreimage F) = ∅ := by
  have hsep := jordan_curve_theorem hC
  have : ConnectedSpace (outside C) :=
    isConnected_iff_connectedSpace.mp hsep.isConnected_outside
  rcases isClopen_iff.mp
      (componentRange_isClopen F hlocal hboundary outside_subset_compl) with hempty | hfull
  · exact hempty
  · exfalso
    apply hsep.not_isBounded_outside
    apply (isCompact_range F.continuous).isBounded.subset
    intro y hy
    obtain ⟨z, hz⟩ := mem_range.mp (hfull.symm ▸ mem_univ (⟨y, hy⟩ : outside C))
    exact ⟨z.val, congrArg Subtype.val hz⟩

lemma not_mem_outside (hC : IsJordanCurve C) (z : ClosedDisk) :
    F z ∉ outside C := by
  intro hz
  have hr := mem_range_self (f := (outside C).restrictPreimage F) ⟨z, hz⟩
  rw [outside_restricted_range_empty F hlocal hboundary hC] at hr
  exact hr

lemma interior_not_mem_curve (hC : IsJordanCurve C) {z : ClosedDisk}
    (hz : z ∈ diskInterior) : F z ∉ C := by
  intro hFC
  obtain ⟨e, he, hFe⟩ := hlocal z hz
  have hopen : IsOpen (F '' e.source) := by
    rw [hFe, e.image_source_eq_target]
    exact e.open_target
  have hmem : F z ∈ F '' e.source := mem_image_of_mem F he
  have hclosure : F z ∈ closure (outside C) := by
    rw [← (jordan_curve_theorem hC).frontier_outside] at hFC
    exact frontier_subset_closure hFC
  obtain ⟨w, hw, hwout⟩ :=
    (_root_.mem_closure_iff.mp hclosure) (F '' e.source) hopen hmem
  obtain ⟨v, _, hv⟩ := hw
  exact not_mem_outside F hlocal hboundary hC v (hv ▸ hwout)

lemma interior_mem_inside (hC : IsJordanCurve C) {z : ClosedDisk}
    (hz : z ∈ diskInterior) : F z ∈ inside C := by
  have hnot := interior_not_mem_curve F hlocal hboundary hC hz
  have hunion : F z ∈ inside C ∪ outside C := by
    rw [inside_union_outside]
    exact hnot
  exact hunion.resolve_right (not_mem_outside F hlocal hboundary hC z)

/-- The actual interior image is precisely the bounded Jordan component. -/
theorem image_diskInterior_eq_inside (hC : IsJordanCurve C) :
    F '' diskInterior = inside C := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact interior_mem_inside F hlocal hboundary hC hz
  · have hsep := jordan_curve_theorem hC
    have : ConnectedSpace (inside C) :=
      isConnected_iff_connectedSpace.mp hsep.isConnected_inside
    let z : ClosedDisk := ⟨0, by simp⟩
    have hz : z ∈ diskInterior := by simp [z, diskInterior]
    have hFz := interior_mem_inside F hlocal hboundary hC hz
    have hfull := (componentRange_isClopen F hlocal hboundary inside_subset_compl).eq_univ
      ⟨_, mem_range_self (⟨z, hFz⟩ : F ⁻¹' inside C)⟩
    intro y hy
    obtain ⟨w, hw⟩ := mem_range.mp (hfull.symm ▸ mem_univ (⟨y, hy⟩ : inside C))
    exact ⟨w.val, preimage_subset_diskInterior F hboundary inside_subset_compl w.property,
      congrArg Subtype.val hw⟩

end WP.Topology.JordanDisk
