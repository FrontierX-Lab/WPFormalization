import Papers.WP.Proof.Topology.RetainedPantsChart.BoundaryComponents
import Mathlib.Topology.Order.DenselyOrdered

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Function Topology
open scoped unitInterval

namespace WP.Topology.RetainedPantsChart
open LeanEval.Topology.ClassificationOfSurfaces
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open WP.Topology.PlanarJordanBridge

local instance : T2Space StockPants := orientable_quotient_t2 0 3 (Or.inr (by decide))

abbrev originalCapping : StockPants → SphereRepresentative := planarCapping 3 (by decide)
abbrev originalCapCenter (j : Fin 3) : SphereRepresentative := planarCapCenter 3 (by decide) j

theorem originalCapping_continuous : Continuous originalCapping := continuous_planarCapping 3 (by decide)

theorem originalCapping_surjective : Surjective originalCapping := surjective_planarCapping 3 (by decide)

theorem originalCapCenter_injective : Injective originalCapCenter := planarCapCenter_injective 3 (by decide)

private theorem originalCapping_quotient : IsQuotientMap originalCapping :=
  originalCapping_continuous.isClosedMap.isQuotientMap originalCapping_continuous originalCapping_surjective

private theorem cappingFiber_stays_in_layer (j : Fin 3) (s : UnitCircle) (d : I) (y : StockPants)
    (he : originalCapping (collarCylinder j (s,d)) = originalCapping y) :
    ∃ t : UnitCircle, collarCylinder j (t,d) = y := by
  by_cases hd : d = 0
  · subst d
    have hx : collarCylinder j (s,0) ∈ freeCircleSet 0 3 j :=
      collarCylinder_at_zero j ▸ mem_range_self s
    have hcap := (planarCapping_eq_center_iff 3 (by decide) j _).mpr hx
    have hy := (planarCapping_eq_center_iff 3 (by decide) j y).mp (he.symm.trans hcap)
    rw [← collarCylinder_at_zero j] at hy
    exact hy
  · have hx : collarCylinder j (s,d) ∉ freeSideSet 0 3 := fun h =>
      hd ((collarCylinder_mem_freeSideSet_iff j s d).mp h)
    exact ⟨s,eq_of_planarCapping_eq_of_notMem_freeSideSet 3 (by decide) hx he⟩

def removedCap (j : Fin 3) : Set SphereRepresentative := originalCapping '' openCollar j (1/2)

def closedCap (j : Fin 3) : Set SphereRepresentative := originalCapping '' closedCollar j (1/2)

def retainedSphereRegion (j : Fin 3) : Set SphereRepresentative := (removedCap j)ᶜ

def capBoundaryPoint (j : Fin 3) (s : UnitCircle) : SphereRepresentative :=
  originalCapping (collarCylinder j (s,halfDepth))

def capBoundary (j : Fin 3) : Set SphereRepresentative := range (capBoundaryPoint j)

theorem continuous_capBoundaryPoint (j : Fin 3) : Continuous (capBoundaryPoint j) :=
  originalCapping_continuous.comp ((continuous_collarCylinder j).comp (continuous_id.prodMk continuous_const))

theorem capBoundaryPoint_injective (j : Fin 3) : Injective (capBoundaryPoint j) := by
  intro s t h
  have hN : collarCylinder j (s,halfDepth) ∉ freeSideSet 0 3 := by
    intro he
    have hh := (collarCylinder_mem_freeSideSet_iff j s halfDepth).mp he
    have hval := congrArg Subtype.val hh
    change (1/2 : ℝ) = 0 at hval
    norm_num at hval
  exact congrArg Prod.fst (collarCylinder_injective j
    (eq_of_planarCapping_eq_of_notMem_freeSideSet 3 (by decide) hN h))

theorem preimage_removedCap (j : Fin 3) :
    originalCapping ⁻¹' removedCap j = openCollar j (1/2) := by
  ext x
  constructor
  · rintro ⟨_,⟨s,d,hd,rfl⟩,he⟩
    obtain ⟨t,ht⟩ := cappingFiber_stays_in_layer j s d x he
    exact ⟨t,d,hd,ht⟩
  · intro hx
    exact mem_image_of_mem _ hx

theorem removedCap_open (j : Fin 3) : IsOpen (removedCap j) := by
  apply originalCapping_quotient.isOpen_preimage.mp
  rw [preimage_removedCap]
  exact isOpen_openCollar j _ (by norm_num)

theorem retainedSphereRegion_closed (j : Fin 3) : IsClosed (retainedSphereRegion j) :=
  (removedCap_open j).isClosed_compl

theorem retainedSphereRegion_compact (j : Fin 3) : IsCompact (retainedSphereRegion j) :=
  (retainedSphereRegion_closed j).isCompact

theorem closedCap_closed (j : Fin 3) : IsClosed (closedCap j) :=
  ((closedCollar_compact j _).image originalCapping_continuous).isClosed

private theorem closedCap_eq_union (j : Fin 3) : closedCap j = removedCap j ∪ capBoundary j := by
  unfold closedCap removedCap capBoundary
  have h : closedCollar j (1/2) = openCollar j (1/2) ∪
      range (fun s : UnitCircle => collarCylinder j (s,halfDepth)) :=
    closedCollar_eq_open_union_level j halfDepth
  rw [h, image_union, ← Set.range_comp]
  rfl

theorem capBoundary_subset_region (j : Fin 3) : capBoundary j ⊆ retainedSphereRegion j := by
  rintro _ ⟨s,rfl⟩ h
  change originalCapping (collarCylinder j (s,halfDepth)) ∈ removedCap j at h
  have h' : collarCylinder j (s,halfDepth) ∈ openCollar j (1/2) := by
    have hh : collarCylinder j (s,halfDepth) ∈ originalCapping ⁻¹' removedCap j := h
    rwa [preimage_removedCap] at hh
  obtain ⟨u,d,hd,he⟩ := h'
  have e : d = halfDepth := congrArg Prod.snd (collarCylinder_injective j he)
  subst d
  exact (lt_irrefl _ hd)

private theorem capBoundary_subset_closure_removed (j : Fin 3) :
    capBoundary j ⊆ closure (removedCap j) := by
  rintro _ ⟨s,rfl⟩
  let f (d : I) := originalCapping (collarCylinder j (s,d))
  have hCont : Continuous f := originalCapping_continuous.comp
    ((continuous_collarCylinder j).comp (continuous_const.prodMk continuous_id))
  have hNonempty : (Iio halfDepth).Nonempty := ⟨0,by change (0 : ℝ) < 1/2; norm_num⟩
  have hm : halfDepth ∈ closure (Iio halfDepth) := by
    rw [closure_Iio' hNonempty]
    exact self_mem_Iic
  apply closure_mono (t := removedCap j) (s := f '' Iio halfDepth) _
    (image_closure_subset_closure_image hCont (mem_image_of_mem _ hm))
  rintro _ ⟨d,hd,rfl⟩
  exact ⟨collarCylinder j (s,d),⟨s,d,hd,rfl⟩,rfl⟩

/-- The exact frontier of the compact complementary region is the actual mid-collar circle. -/
theorem frontier_retainedSphereRegion (j : Fin 3) :
    frontier (retainedSphereRegion j) = capBoundary j := by
  rw [frontier_eq_closure_inter_closure, (retainedSphereRegion_closed j).closure_eq]
  change retainedSphereRegion j ∩ closure ((removedCap j)ᶜᶜ) = capBoundary j
  rw [compl_compl]
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hr,hx⟩
    have hc : x ∈ closedCap j :=
      closure_minimal (fun _ h' => (closedCap_eq_union j).symm ▸ Or.inl h') (closedCap_closed j) hx
    exact ((closedCap_eq_union j) ▸ hc).resolve_left hr
  · intro x hx
    exact ⟨capBoundary_subset_region j hx, capBoundary_subset_closure_removed j hx⟩

theorem originalCapCenter_mem_removedCap (j : Fin 3) : originalCapCenter j ∈ removedCap j := by
  let s : UnitCircle := circleParam 0
  have hs : collarCylinder j (s,0) ∈ freeCircleSet 0 3 j := collarCylinder_at_zero j ▸ mem_range_self s
  exact ⟨collarCylinder j (s,0), ⟨s,0,by change (0 : ℝ) < 1/2; norm_num,rfl⟩,
    (planarCapping_eq_center_iff 3 (by decide) j _).mpr hs⟩

theorem originalCapCenter_notMem_closedCap {j k : Fin 3} (hk : k ≠ j) : originalCapCenter k ∉ closedCap j := by
  rintro ⟨_,⟨s,d,_,rfl⟩,he⟩
  have hs := (planarCapping_eq_center_iff 3 (by decide) k (collarCylinder j (s,d))).mp he
  have hd := (collarCylinder_mem_freeSideSet_iff j s d).mp (mem_iUnion.mpr ⟨k,hs⟩)
  subst d
  have hs' : collarCylinder j (s,0) ∈ freeCircleSet 0 3 j := collarCylinder_at_zero j ▸ mem_range_self s
  exact (Set.disjoint_left.mp (freeCircleSet_disjoint hk)) hs hs'

theorem originalCapCenter_mem_region_interior {j k : Fin 3} (hk : k ≠ j) :
    originalCapCenter k ∈ interior (retainedSphereRegion j) := by
  apply interior_maximal _ (closedCap_closed j).isOpen_compl
    (originalCapCenter_notMem_closedCap hk)
  exact compl_subset_compl.mpr (fun _ h => (closedCap_eq_union j).symm ▸ Or.inl h)

end WP.Topology.RetainedPantsChart
