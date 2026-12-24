import Papers.WP.Proof.Topology.RetainedPantsChart.CollarStretch
import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.RetainedStandardPants

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Topology
open scoped unitInterval

namespace WP.Topology.RetainedPantsChart
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open WP.V5.Spectral.NativePantsBoundaryProof

private abbrev Valid : 1 ≤ 0 ∨ 1 ≤ 3 := Or.inr (by decide)
private abbrev Boundary := freeSideSet 0 3
private abbrev Pieces := Fin 3 → Set Boundary

private def freeComponents : Pieces := fun j => {x | x.val ∈ freeCircleSet 0 3 j}

private theorem freeComponents_eq_sigma_image (j : Fin 3) :
    freeComponents j = freeSideHomeomorph 0 3 Valid ''
      range (@Sigma.mk (Fin 3) (fun _ => AddCircle (1 : ℝ)) j) := by
  ext x
  constructor
  · intro hx
    let p : freeCircleSet 0 3 j := ⟨x.val,hx⟩
    let v := (freeCircleHomeomorph 0 3 Valid j).symm p
    refine ⟨⟨j,v⟩,mem_range_self v,Subtype.ext ?_⟩
    change (freeCircleHomeomorph 0 3 Valid j v).val = x.val
    exact congrArg Subtype.val ((freeCircleHomeomorph 0 3 Valid j).apply_symm_apply p)
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact (freeCircleHomeomorph 0 3 Valid j w).property

private theorem freeComponents_clopen (j : Fin 3) : IsClopen (freeComponents j) := by
  rw [freeComponents_eq_sigma_image]
  exact ⟨(freeSideHomeomorph 0 3 Valid).isClosedMap _ isClosed_range_sigmaMk,
    (freeSideHomeomorph 0 3 Valid).isOpenMap _ isOpen_range_sigmaMk⟩

private theorem freeComponents_disjoint : Pairwise (fun j k => Disjoint (freeComponents j) (freeComponents k)) := by
  intro j k hjk
  apply Set.disjoint_left.mpr
  rintro x ⟨s,hs⟩ ⟨t,ht⟩
  exact hjk ((freeArc_eq_iff 0 3 Valid j k s t).mp (hs.trans ht.symm)).1

private theorem freeComponents_union : ⋃ j, freeComponents j = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨j,hj⟩ := mem_iUnion.mp x.property
  exact mem_iUnion.mpr ⟨j,hj⟩

private theorem freeComponents_connected (j : Fin 3) : IsConnected (freeComponents j) := by
  rw [freeComponents_eq_sigma_image, ← Set.range_comp]
  exact isConnected_range ((freeSideHomeomorph 0 3 Valid).continuous.comp continuous_sigmaMk)

/-- The exact three physical boundary components of the original stock model. -/
def freeComponentIndex : ConnectedComponents Boundary ≃ Fin 3 :=
  ConnectedComponents.equivOfIsClopenOfIsConnected
    freeComponents_clopen freeComponents_disjoint freeComponents_union freeComponents_connected

private theorem freeComponentIndex_of_mem (x : Boundary) {j : Fin 3}
    (hx : x.val ∈ freeCircleSet 0 3 j) : freeComponentIndex (ConnectedComponents.mk x) = j :=
  ConnectedComponents.equivOfIsClopenOfIsConnected_mk
      freeComponents_clopen freeComponents_disjoint freeComponents_union freeComponents_connected x hx

abbrev nextBoundary (j : Fin 3) : Fin 3 := j + 1
abbrev lastBoundary (j : Fin 3) : Fin 3 := j + 2

theorem nextBoundary_ne (j : Fin 3) : nextBoundary j ≠ j := by fin_cases j <;> decide

theorem lastBoundary_ne (j : Fin 3) : lastBoundary j ≠ j := by fin_cases j <;> decide

theorem otherBoundaries_ne (j : Fin 3) : nextBoundary j ≠ lastBoundary j := by fin_cases j <;> decide

theorem ne_iff_otherBoundary (j k : Fin 3) : k ≠ j ↔ k = nextBoundary j ∨ k = lastBoundary j := by
  fin_cases j <;> fin_cases k <;> decide

def removedFreeCircles (j : Fin 3) : Set StockPants :=
  freeCircleSet 0 3 (nextBoundary j) ∪ freeCircleSet 0 3 (lastBoundary j)

theorem removedFreeCircles_subset (j : Fin 3) : removedFreeCircles j ⊆ Boundary := by
  rintro x (h | h)
  · exact mem_iUnion.mpr ⟨nextBoundary j,h⟩
  · exact mem_iUnion.mpr ⟨lastBoundary j,h⟩

theorem freeCircleSet_disjoint {j k : Fin 3} (h : j ≠ k) :
    Disjoint (freeCircleSet 0 3 j) (freeCircleSet 0 3 k) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨s,hs⟩ ⟨t,ht⟩
  exact h ((freeArc_eq_iff 0 3 Valid j k s t).mp (hs.trans ht.symm)).1

theorem isOpen_compl_removedFreeCircles (j : Fin 3) : IsOpen (removedFreeCircles j)ᶜ := by
  letI : T2Space StockPants := orientable_quotient_t2 0 3 Valid
  change IsOpen (freeCircleSet 0 3 (nextBoundary j) ∪ freeCircleSet 0 3 (lastBoundary j))ᶜ
  exact ((isCompact_range (continuous_freeArc 0 3 (nextBoundary j))).isClosed.union
    (isCompact_range (continuous_freeArc 0 3 (lastBoundary j))).isClosed).isOpen_compl

/-- Retaining the designated component removes both other circles in their entirety. -/
theorem retainedPantsSet_eq_compl_removedFreeCircles (physical : StandardPantsBoundaryComponent) :
    retainedPantsSet physical = (removedFreeCircles (freeComponentIndex physical))ᶜ := by
  let j := freeComponentIndex physical
  ext x
  change (∀ hx : x ∈ Boundary, ConnectedComponents.mk (⟨x,hx⟩ : Boundary) = physical) ↔
    x ∉ removedFreeCircles j
  constructor
  · intro he hx
    have hxB := removedFreeCircles_subset j hx
    have hIndex := congrArg freeComponentIndex (he hxB)
    rcases hx with hx | hx
    · exact nextBoundary_ne j ((freeComponentIndex_of_mem ⟨x,hxB⟩ hx).symm.trans hIndex)
    · exact lastBoundary_ne j ((freeComponentIndex_of_mem ⟨x,hxB⟩ hx).symm.trans hIndex)
  · intro hx hxB
    obtain ⟨k,hk⟩ := mem_iUnion.mp hxB
    have hIndex := freeComponentIndex_of_mem ⟨x,hxB⟩ hk
    have hk' : k = j := by
      by_contra hn
      rcases (ne_iff_otherBoundary j k).mp hn with rfl | rfl
      · exact hx (Or.inl hk)
      · exact hx (Or.inr hk)
    exact freeComponentIndex.injective (hIndex.trans hk')

end WP.Topology.RetainedPantsChart
