import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicStripFrontier
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSurgery
import Mathlib.Topology.Connected.Basic

/-! Changing the side of a closed disk along an exposed interface.
The frontier is the relative frontier in the original space. In particular,
a disk attached to a physical boundary need not count its waist subarc as
part of that frontier. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory Topology

private theorem frontier_eq_sdiff_of_inter_compl_eq {X : Type*} [TopologicalSpace X]
    {D E K : Set X} (hK : IsClosed K) (hOff : E ∩ Kᶜ = D ∩ Kᶜ)
    (hNo : frontier E ⊆ Kᶜ) :
    frontier E = frontier D \ K := by
  calc
    frontier E = frontier E ∩ Kᶜ := (inter_eq_left.mpr hNo).symm
    _ = frontier (E ∩ Kᶜ) ∩ Kᶜ := (frontier_inter_open_inter hK.isOpen_compl).symm
    _ = frontier (D ∩ Kᶜ) ∩ Kᶜ := by rw [hOff]
    _ = frontier D \ K := frontier_inter_open_inter hK.isOpen_compl

/-- If a frontier-free connected outer neighborhood of a closed region
lies in one side, the whole region can be assigned that side. The old
frontier outside the region is unchanged and all frontier inside it is
removed. -/
theorem remove_closed_disk_frontier {X : Type*} [TopologicalSpace X]
    (D K U : Set X) (hD : IsOpen D) (hK : IsClosed K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hconn : IsPreconnected (U \ K))
    (hfree : Disjoint (U \ K) (frontier D)) :
    ∃ E : Set X, (E = D ∪ K ∨ E = D \ K) ∧
      IsOpen E ∧ frontier E = frontier D \ K := by
  have hcover : U \ K ⊆ D ∪ (closure D)ᶜ := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inl hxD
    · exact Or.inr (fun hcl => Set.disjoint_left.mp hfree hx
        (show x ∈ closure D \ interior D from ⟨hcl, hD.interior_eq.symm ▸ hxD⟩))
  have hd : Disjoint D (closure D)ᶜ :=
    Set.disjoint_left.mpr (fun _ hx hnot => hnot (subset_closure hx))
  rcases hconn.subset_or_subset hD isClosed_closure.isOpen_compl hd hcover with hfill | hempty
  · have heq : D ∪ K = D ∪ U := by
      apply Subset.antisymm (union_subset_union subset_rfl hKU)
      rintro x (hx | hx)
      · exact Or.inl hx
      · by_cases hxK : x ∈ K
        · exact Or.inr hxK
        · exact Or.inl (hfill ⟨hx, hxK⟩)
    have hE : IsOpen (D ∪ K) := heq ▸ hD.union hU
    refine ⟨D ∪ K, Or.inl rfl, hE,
      frontier_eq_sdiff_of_inter_compl_eq hK ?_ ?_⟩
    · ext x
      simp only [mem_inter_iff, mem_union, mem_compl_iff]
      exact ⟨fun ⟨h, hKx⟩ => ⟨h.resolve_right hKx, hKx⟩,
        fun ⟨hxD, hxK⟩ => ⟨Or.inl hxD, hxK⟩⟩
    · intro x hx hxK
      exact hx.2 (hE.interior_eq.symm ▸ Or.inr hxK)
  · let E := D \ K
    have hext : E ⊆ Uᶜ := fun x hx hxU =>
      hempty ⟨hxU, hx.2⟩ (subset_closure hx.1)
    have hcl : closure E ⊆ Uᶜ := closure_minimal hext hU.isClosed_compl
    refine ⟨E, Or.inr rfl, hD.sdiff hK,
      frontier_eq_sdiff_of_inter_compl_eq hK ?_ ?_⟩
    · exact inter_eq_left.mpr (fun _ hx => hx.2)
    · exact fun x hx hxK => hcl (frontier_subset_closure hx) (hKU hxK)

/-- The exact same fill or empty operation changes area by at most the
area of the removed disk. -/
theorem remove_closed_disk_frontier_area {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (D K U : Set X) (hD : IsOpen D) (hK : IsClosed K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hconn : IsPreconnected (U \ K))
    (hfree : Disjoint (U \ K) (frontier D)) :
    ∃ E : Set X, IsOpen E ∧ frontier E = frontier D \ K ∧
      |μ.real E - μ.real D| ≤ μ.real K := by
  obtain ⟨E, hE, hOpen, hfrontier⟩ :=
    remove_closed_disk_frontier D K U hD hK hU hKU hconn hfree
  have h := area_change_after_strip_assignment μ D K
  rw [hK.closure_eq] at h
  exact ⟨E, hOpen, hfrontier, hE.elim (· ▸ h.1) (· ▸ h.2)⟩

/-- Finite successive removals preserve exactly the old frontier away
from the removed regions. Each area charge is paid once, and the smaller
side loses at most the sum of the charges. -/
theorem remove_finite_closed_disks_frontier_area {X ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (D : Set X) (hD : IsOpen D) (s : Finset ι) (K U : ι → Set X)
    (hK : ∀ i ∈ s, IsClosed (K i))
    (hU : ∀ i ∈ s, IsOpen (U i)) (hKU : ∀ i ∈ s, K i ⊆ U i)
    (hconn : ∀ i ∈ s, IsPreconnected (U i \ K i))
    (hfree : ∀ i ∈ s, Disjoint (U i \ K i) (frontier D)) :
    ∃ E : Set X, IsOpen E ∧ frontier E = frontier D \ (⋃ i ∈ s, K i) ∧
      |μ.real E - μ.real D| ≤ ∑ i ∈ s, μ.real (K i) ∧
      min (μ.real D) (μ.real univ - μ.real D) - (∑ i ∈ s, μ.real (K i)) ≤
        min (μ.real E) (μ.real univ - μ.real E) := by
  classical
  have hmain : ∃ E : Set X, IsOpen E ∧ frontier E = frontier D \ (⋃ i ∈ s, K i) ∧
      |μ.real E - μ.real D| ≤ ∑ i ∈ s, μ.real (K i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨D, hD, by simp, by simp⟩
    | @insert i s hi ih =>
      have hs {j} (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
      obtain ⟨E, hE, hEfront, hEarea⟩ := ih (fun _ ha => hK _ (hs ha))
        (fun _ ha => hU _ (hs ha)) (fun _ ha => hKU _ (hs ha))
        (fun _ ha => hconn _ (hs ha)) (fun _ ha => hfree _ (hs ha))
      have hii : i ∈ insert i s := Finset.mem_insert_self i s
      have hEi : Disjoint (U i \ K i) (frontier E) :=
        (hfree i hii).mono_right (hEfront ▸ sdiff_subset)
      obtain ⟨F, hF, hFfront, hFarea⟩ := remove_closed_disk_frontier_area μ E (K i) (U i)
        hE (hK i hii) (hU i hii) (hKU i hii) (hconn i hii) hEi
      refine ⟨F, hF, ?_, ?_⟩
      · rw [hFfront, hEfront, Finset.set_biUnion_insert, sdiff_sdiff, union_comm]
      · rw [Finset.sum_insert hi]
        calc
          |μ.real F - μ.real D| =
              |(μ.real F - μ.real E) + (μ.real E - μ.real D)| := by ring_nf
          _ ≤ |μ.real F - μ.real E| + |μ.real E - μ.real D| := abs_add_le _ _
          _ ≤ _ := add_le_add hFarea hEarea
  obtain ⟨E, hE, hfrontier, harea⟩ := hmain
  exact ⟨E, hE, hfrontier, harea, smaller_side_area_after_transport harea⟩

end WP.Spectral.RelativeGeodesic
