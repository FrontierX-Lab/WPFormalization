import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicStripFrontier

/-! Simultaneous assignments of finitely many collar strips with disjoint
closures. The original frontier is retained away from the strips, and
each new seam is counted only on the trace of the opposite side. -/

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory
open scoped BigOperators ENNReal

variable {X ι : Type*} [TopologicalSpace X]

/-- The open side obtained by filling the strips indexed by `P` and
emptying the closed strips indexed by `N`. -/
def assignedRelativeSide (D : Set X) (V : ι → Set X) (P N : Finset ι) : Set X :=
  (D ∪ ⋃ i ∈ P, V i) \ closure (⋃ i ∈ N, V i)

private theorem disjoint_finite_strip_closures (V : ι → Set X) (P N : Finset ι)
    (hPN : Disjoint P N) (hpair : Pairwise (fun i j => Disjoint (closure (V i)) (closure (V j)))) :
    Disjoint (closure (⋃ i ∈ P, V i)) (closure (⋃ i ∈ N, V i)) := by
  rw [P.closure_biUnion, N.closure_biUnion]
  refine Set.disjoint_left.mpr fun x hxP hxN => ?_
  simp only [mem_iUnion, exists_prop] at hxP hxN
  obtain ⟨i, hi, hx⟩ := hxP
  obtain ⟨j, hj, hy⟩ := hxN
  have hij : i ≠ j := fun h => Finset.disjoint_left.mp hPN hi (h ▸ hj)
  exact Set.disjoint_left.mp (hpair hij) hx hy

theorem frontier_after_finite_strip_assignment_subset (D : Set X) (V : ι → Set X) (P N : Finset ι)
    (hD : IsOpen D) (hV : ∀ i, IsOpen (V i)) (hPN : Disjoint P N)
    (hpair : Pairwise (fun i j => Disjoint (closure (V i)) (closure (V j)))) :
    frontier (assignedRelativeSide D V P N) ⊆
      ((frontier D \ ((⋃ i ∈ P, V i) ∪ (⋃ i ∈ N, V i))) ∪
        (⋃ i ∈ P, frontier (V i) \ D)) ∪ (⋃ i ∈ N, frontier (V i) ∩ closure D) := by
  let U := ⋃ i ∈ P, V i
  let W := ⋃ i ∈ N, V i
  have hU : IsOpen U := isOpen_iUnion fun i => isOpen_iUnion fun _ => hV i
  have hW : IsOpen W := isOpen_iUnion fun i => isOpen_iUnion fun _ => hV i
  have hsep : Disjoint (closure U) (closure W) := disjoint_finite_strip_closures V P N hPN hpair
  intro x hx
  change x ∈ frontier ((D ∪ U) \ closure W) at hx
  rcases frontier_diff_closed_strip_subset (D ∪ U) W (hD.union hU) hW hx with hkeep | hempty
  · rcases frontier_union_strip_subset D U hD hU hkeep.1 with hold | hfill
    · exact Or.inl (Or.inl ⟨hold.1, fun h => h.elim hold.2 hkeep.2⟩)
    · apply Or.inl ∘ Or.inr
      obtain ⟨i, hi, hxi⟩ := show ∃ i, i ∈ P ∧ x ∈ frontier (V i) from
        by simpa only [mem_iUnion, exists_prop] using P.frontier_biUnion_subset V hfill.1
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, ⟨hxi, hfill.2⟩⟩⟩
  · apply Or.inr
    obtain ⟨i, hi, hxi⟩ := show ∃ i, i ∈ N ∧ x ∈ frontier (V i) from
      by simpa only [mem_iUnion, exists_prop] using N.frontier_biUnion_subset V hempty.1
    have hxD : x ∈ closure D := by
      have h := hempty.2
      rw [closure_union] at h
      exact h.resolve_right (fun hxu => Set.disjoint_left.mp hsep hxu hempty.1.1)
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, ⟨hxi, hxD⟩⟩⟩

/-- If the cleared boundary is covered by the open strips, their
simultaneous assignment leaves the new frontier disjoint from it. -/
theorem disjoint_frontier_after_finite_strip_assignment (D B : Set X) (V : ι → Set X)
    (P N : Finset ι) (hD : IsOpen D) (hV : ∀ i, IsOpen (V i)) (hPN : Disjoint P N)
    (hpair : Pairwise (fun i j => Disjoint (closure (V i)) (closure (V j))))
    (hB : B ⊆ (⋃ i ∈ P, V i) ∪ (⋃ i ∈ N, V i)) :
    Disjoint B (frontier (assignedRelativeSide D V P N)) := by
  let U := ⋃ i ∈ P, V i
  let W := ⋃ i ∈ N, V i
  have hW : IsOpen W := isOpen_iUnion fun i => isOpen_iUnion fun _ => hV i
  have hU : IsOpen U := isOpen_iUnion fun i => isOpen_iUnion fun _ => hV i
  have hsep : Disjoint (closure U) (closure W) := disjoint_finite_strip_closures V P N hPN hpair
  refine Set.disjoint_left.mpr fun x hx hfront => ?_
  rcases hB hx with hxU | hxW
  · have hsub : U ⊆ assignedRelativeSide D V P N := fun x hx =>
      ⟨Or.inr hx, fun hw => Set.disjoint_left.mp hsep (subset_closure hx) hw⟩
    exact hfront.2 (interior_mono hsub (hU.interior_eq.symm ▸ hxU))
  · exact Set.disjoint_left.mp
      (disjoint_frontier_after_strip_assignment (D ∪ U) W W (hD.union hU) hW subset_rfl).2
      hxW hfront

/-- For one-dimensional Hausdorff measure, this bounds the perimeter after
assigning all strips by the surviving old frontier and the inner seams. -/
theorem measure_frontier_after_finite_strip_assignment_le [MeasurableSpace X]
    (ν : Measure X) (D : Set X) (V : ι → Set X) (P N : Finset ι)
    (hD : IsOpen D) (hV : ∀ i, IsOpen (V i)) (hPN : Disjoint P N)
    (hpair : Pairwise (fun i j => Disjoint (closure (V i)) (closure (V j)))) :
    ν (frontier (assignedRelativeSide D V P N)) ≤
      ν (frontier D \ ((⋃ i ∈ P, V i) ∪ (⋃ i ∈ N, V i))) +
        (∑ i ∈ P, ν (frontier (V i) \ D)) +
        (∑ i ∈ N, ν (frontier (V i) ∩ closure D)) := by
  let old := frontier D \ ((⋃ i ∈ P, V i) ∪ (⋃ i ∈ N, V i))
  let fill i := frontier (V i) \ D
  let empty i := frontier (V i) ∩ closure D
  calc
    _ ≤ ν ((old ∪ (⋃ i ∈ P, fill i)) ∪ (⋃ i ∈ N, empty i)) := measure_mono
      (frontier_after_finite_strip_assignment_subset D V P N hD hV hPN hpair)
    _ ≤ ν (old ∪ (⋃ i ∈ P, fill i)) + ν (⋃ i ∈ N, empty i) := measure_union_le _ _
    _ ≤ _ := add_le_add
      ((measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le P fill)))
      (measure_biUnion_finset_le N empty)

/-- The total area change is bounded by the sum of the closed strip areas. -/
theorem area_change_after_finite_strip_assignment [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (D : Set X) (V : ι → Set X) (P N : Finset ι) :
    |μ.real (assignedRelativeSide D V P N) - μ.real D| ≤
      (∑ i ∈ P, μ.real (closure (V i))) + (∑ i ∈ N, μ.real (closure (V i))) := by
  let U := ⋃ i ∈ P, V i
  let W := ⋃ i ∈ N, V i
  have hu : μ.real (closure U) ≤ ∑ i ∈ P, μ.real (closure (V i)) := by
    rw [show closure U = ⋃ i ∈ P, closure (V i) from P.closure_biUnion V]
    exact measureReal_biUnion_finset_le P (fun i => closure (V i))
  have hw : μ.real (closure W) ≤ ∑ i ∈ N, μ.real (closure (V i)) := by
    rw [show closure W = ⋃ i ∈ N, closure (V i) from N.closure_biUnion V]
    exact measureReal_biUnion_finset_le N (fun i => closure (V i))
  have hfill := (area_change_after_strip_assignment μ D U).1.trans hu
  have hempty := (area_change_after_strip_assignment μ (D ∪ U) W).2.trans hw
  calc
    _ ≤ |μ.real (assignedRelativeSide D V P N) - μ.real (D ∪ U)| +
        |μ.real (D ∪ U) - μ.real D| := abs_sub_le _ _ _
    _ ≤ _ := by rw [add_comm]; exact add_le_add hfill hempty

end WP.Spectral.RelativeGeodesic
