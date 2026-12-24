import Papers.WP.Proof.Topology.RetainedPantsChart.CappedRegion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Topology
open scoped unitInterval

namespace WP.Topology.RetainedPantsChart
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open WP.Topology.PlanarJordanBridge
open LeanEval.Topology.ClassificationOfSurfaces (SphereRepresentative)

local instance : T2Space StockPants :=
  orientable_quotient_t2 0 3 (Or.inr (by decide))

private theorem originalBoundary_subset_collar (j : Fin 3) :
    freeCircleSet 0 3 j ⊆ closedCollar j 1 := by
  rw [← collarCylinder_at_zero]
  rintro _ ⟨s,rfl⟩
  exact ⟨s,0,by norm_num,rfl⟩

private theorem retained_freeCircle (j : Fin 3) {x : StockPants}
    (h : x ∉ removedFreeCircles j) (hx : x ∈ freeSideSet 0 3) :
    x ∈ freeCircleSet 0 3 j := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp hx
  by_cases he : k = j
  · rwa [he] at hk
  · rcases (ne_iff_otherBoundary j k).mp he with rfl | rfl
    · exact (h (Or.inl hk)).elim
    · exact (h (Or.inr hk)).elim

private theorem stretch_notMem_boundary_of_mem_collar (j : Fin 3) {x : StockPants}
    (h : x ∈ closedCollar j 1) : stretchStockCollar j x ∉ freeSideSet 0 3 := by
  obtain ⟨s,d,_,rfl⟩ := h
  rw [stretchStockCollar_on, collarCylinder_mem_freeSideSet_iff]
  intro h
  have he := congrArg Subtype.val h
  change (1 + d.val) / 2 = 0 at he
  linarith [d.property.1]

private theorem stretch_notMem_boundary (j : Fin 3) {x : StockPants}
    (hx : x ∉ removedFreeCircles j) : stretchStockCollar j x ∉ freeSideSet 0 3 := by
  by_cases h : x ∈ closedCollar j 1
  · exact stretch_notMem_boundary_of_mem_collar j h
  · rw [stretchStockCollar_eq_self j (fun he => h (openCollar_subset_closedCollar j le_rfl he))]
    exact fun hB => h (originalBoundary_subset_collar j (retained_freeCircle j hx hB))

private theorem stretch_on_other_circle {j k : Fin 3} (hk : k ≠ j) {x : StockPants}
    (hx : x ∈ freeCircleSet 0 3 k) : stretchStockCollar j x = x := by
  apply stretchStockCollar_eq_self
  rintro ⟨s,d,_,rfl⟩
  have hd := (collarCylinder_mem_freeSideSet_iff j s d).mp (mem_iUnion.mpr ⟨k,hx⟩)
  subst d
  have hx' : collarCylinder j (s,0) ∈ freeCircleSet 0 3 j := by
    rw [← collarCylinder_at_zero]
    exact mem_range_self s
  exact (Set.disjoint_left.mp (freeCircleSet_disjoint hk)) hx hx'

def cappedStretch (j : Fin 3) (x : StockPants) : SphereRepresentative :=
  originalCapping (stretchStockCollar j x)

theorem range_cappedStretch (j : Fin 3) : range (cappedStretch j) = retainedSphereRegion j := by
  have hcomp : cappedStretch j = originalCapping ∘ stretchStockCollar j := rfl
  rw [hcomp, Set.range_comp, range_stretchStockCollar]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ h
    exact hy ((Set.ext_iff.mp (preimage_removedCap j) y).mp h)
  · intro hx
    obtain ⟨y,rfl⟩ := originalCapping_surjective x
    exact ⟨y,fun hy => hx ((Set.ext_iff.mp (preimage_removedCap j) y).mpr hy),rfl⟩

theorem cappedStretch_eq_of_retained (j : Fin 3) {x y : StockPants}
    (hx : x ∉ removedFreeCircles j) (he : cappedStretch j x = cappedStretch j y) : x = y :=
  stretchStockCollar_injective j (eq_of_planarCapping_eq_of_notMem_freeSideSet 3 (by decide)
    (stretch_notMem_boundary j hx) he)

theorem cappedStretch_mem_removed_iff (j : Fin 3) (x : StockPants) :
    x ∈ removedFreeCircles j ↔
      cappedStretch j x = originalCapCenter (nextBoundary j) ∨
        cappedStretch j x = originalCapCenter (lastBoundary j) := by
  constructor
  · rintro (h | h)
    · left
      rw [cappedStretch, stretch_on_other_circle (nextBoundary_ne j) h]
      exact (planarCapping_eq_center_iff 3 (by decide) _ _).mpr h
    · right
      rw [cappedStretch, stretch_on_other_circle (lastBoundary_ne j) h]
      exact (planarCapping_eq_center_iff 3 (by decide) _ _).mpr h
  · intro h
    by_contra hx
    have hC := stretch_notMem_boundary j hx
    rcases h with h | h
    · exact hC (mem_iUnion.mpr ⟨nextBoundary j,(planarCapping_eq_center_iff 3 (by decide) _ _).mp h⟩)
    · exact hC (mem_iUnion.mpr ⟨lastBoundary j,(planarCapping_eq_center_iff 3 (by decide) _ _).mp h⟩)

def capToRegion (j : Fin 3) (x : StockPants) : retainedSphereRegion j :=
  ⟨cappedStretch j x,(range_cappedStretch j) ▸ mem_range_self x⟩

private theorem capToRegion_continuous (j : Fin 3) : Continuous (capToRegion j) :=
  (originalCapping_continuous.comp (continuous_stretchStockCollar j)).subtype_mk _

private theorem capToRegion_surjective (j : Fin 3) : Surjective (capToRegion j) := by
  intro x
  have hx : x.val ∈ range (cappedStretch j) := (range_cappedStretch j).symm ▸ x.property
  obtain ⟨y,hy⟩ := hx
  exact ⟨y,Subtype.ext hy⟩

private theorem capToRegion_quotient (j : Fin 3) : IsQuotientMap (capToRegion j) :=
  (capToRegion_continuous j).isClosedMap.isQuotientMap (capToRegion_continuous j)
    (capToRegion_surjective j)

def puncturedRegionSet (j : Fin 3) : Set (retainedSphereRegion j) := {p |
  p.val ≠ originalCapCenter (nextBoundary j) ∧ p.val ≠ originalCapCenter (lastBoundary j)}

private def toPuncturedRegion (j : Fin 3) (x : ↥((removedFreeCircles j)ᶜ)) : puncturedRegionSet j :=
  ⟨capToRegion j x.val, fun he => x.property ((cappedStretch_mem_removed_iff j x.val).mpr (Or.inl he)),
    fun he => x.property ((cappedStretch_mem_removed_iff j x.val).mpr (Or.inr he))⟩

private theorem toPuncturedRegion_continuous (j : Fin 3) : Continuous (toPuncturedRegion j) :=
  ((capToRegion_continuous j).comp continuous_subtype_val).subtype_mk _

private theorem toPuncturedRegion_bijective (j : Fin 3) : Bijective (toPuncturedRegion j) := by
  constructor
  · intro x y h
    exact Subtype.ext (cappedStretch_eq_of_retained j x.property
      (congrArg (fun z : puncturedRegionSet j => z.val.val) h))
  · intro z
    obtain ⟨y,hy⟩ := capToRegion_surjective j z.val
    have hVal : cappedStretch j y = z.val.val := congrArg Subtype.val hy
    have hNot : y ∉ removedFreeCircles j := by
      intro h
      rcases (cappedStretch_mem_removed_iff j y).mp h with h | h
      · exact z.property.1 (hVal.symm.trans h)
      · exact z.property.2 (hVal.symm.trans h)
    exact ⟨⟨y,hNot⟩,Subtype.ext hy⟩

private theorem toPuncturedRegion_open (j : Fin 3) : IsOpenMap (toPuncturedRegion j) := by
  intro s hs
  let t : Set StockPants := Subtype.val '' s
  have hT : IsOpen t := (isOpen_compl_removedFreeCircles j).isOpenEmbedding_subtypeVal.isOpenMap s hs
  have hPre : capToRegion j ⁻¹' (capToRegion j '' t) = t := by
    ext y
    constructor
    · rintro ⟨x,⟨w,hw,rfl⟩,he⟩
      have he' : w.val = y := cappedStretch_eq_of_retained j w.property (congrArg Subtype.val he)
      exact ⟨w,hw,he'⟩
    · intro h
      exact mem_image_of_mem _ h
  have hO : IsOpen (capToRegion j '' t) := by
    apply (capToRegion_quotient j).isOpen_preimage.mp
    rwa [hPre]
  have hE : toPuncturedRegion j '' s =
      Subtype.val ⁻¹' (capToRegion j '' t) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,mem_image_of_mem _ hx,rfl⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
      exact ⟨x,hx,Subtype.ext he⟩
  rw [hE]
  exact hO.preimage continuous_subtype_val

/-- Stretch the retained boundary and cap the two missing circles. -/
def retainedSphereHomeomorph (j : Fin 3) : ↥((removedFreeCircles j)ᶜ) ≃ₜ puncturedRegionSet j :=
  (Equiv.ofBijective (toPuncturedRegion j) (toPuncturedRegion_bijective j)).toHomeomorphOfContinuousOpen
    (toPuncturedRegion_continuous j) (toPuncturedRegion_open j)

theorem retainedSphereHomeomorph_boundary (j : Fin 3) (x : ↥((removedFreeCircles j)ᶜ)) :
    x.val ∈ freeSideSet 0 3 ↔ (retainedSphereHomeomorph j x).val.val ∈ capBoundary j := by
  change x.val ∈ freeSideSet 0 3 ↔ cappedStretch j x.val ∈ capBoundary j
  constructor
  · intro h
    have hx := retained_freeCircle j x.property h
    rw [← collarCylinder_at_zero] at hx
    obtain ⟨s,he⟩ := hx
    refine ⟨s,?_⟩
    rw [← he, cappedStretch, stretchStockCollar_on_zero]
    rfl
  · rintro ⟨s,he⟩
    have he' : cappedStretch j (collarCylinder j (s,0)) = cappedStretch j x.val := by
      change originalCapping (stretchStockCollar j (collarCylinder j (s,0))) = cappedStretch j x.val
      rwa [stretchStockCollar_on_zero]
    rw [cappedStretch_eq_of_retained j x.property he'.symm]
    exact (collarCylinder_mem_freeSideSet_iff j s 0).mpr rfl

end WP.Topology.RetainedPantsChart
