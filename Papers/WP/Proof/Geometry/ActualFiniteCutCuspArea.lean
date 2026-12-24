import Papers.WP.Proof.Geometry.ActualCuspClassAreaBoundary
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspDeformation

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric MeasureTheory _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut
open PrimitiveAxisBridge ConvexDomain WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

/-- The entire original signed cylinder at the unchanged Core3 depth. -/
abbrev finiteCutAreaTailSource (c : ParabolicCuspClass (pieceGroup Δ F z)) : Type :=
  AddCircle (cuspClassShift (pieceGroup Δ F z) c) ×
    Ici (cuspCutHeight (cuspClassShift (pieceGroup Δ F z) c) (finiteCutCoreDepth Δ F z hz))

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

/-- Every actual subset inside this original orbit-domain has exactly its subtype area. -/
theorem finiteCut_area_preimage (A : Set (OrbitSurface (pieceGroup Δ F z)))
    (hA : A ⊆ imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z)) :
    (finiteCutQuotientSurface Δ hf F hs hd z hz).area (Subtype.val ⁻¹' A) =
      OrbitSurface.area (pieceGroup Δ F z) A := by
  change canonicalArea (pieceGroup Δ F z) (pieceDomain Δ F z)
    ((Subtype.val : Space (pieceGroup Δ F z) (pieceDomain Δ F z) → _) ⁻¹' A) = _
  rw [canonicalArea_apply _ _ (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z),
    image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hA]

/-- The actual intrinsic open deep cusp, in the original AreaQ carrier. -/
def finiteCutAreaCusp (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    Set (finiteCutQuotientSurface Δ hf F hs hd z hz).Point :=
  Subtype.val ⁻¹' cuspClassRegionAt (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) c

/-- Its true horocycle, still at this same e, not a physical cut side. -/
def finiteCutAreaHorocycle (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    Set (finiteCutQuotientSurface Δ hf F hs hd z hz).Point :=
  Subtype.val ⁻¹' frontier (cuspClassRegionAt (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) c)

theorem finiteCutAreaCusp_measurable (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    MeasurableSet (finiteCutAreaCusp Δ F z hz hf hs hd c) :=
  (isOpen_cuspClassRegionAt _ _ _).measurableSet.preimage continuous_subtype_val.measurable

theorem finiteCutAreaCusp_area (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    (finiteCutQuotientSurface Δ hf F hs hd z hz).area (finiteCutAreaCusp Δ F z hz hf hs hd c) =
      ENNReal.ofReal (2 * Real.sinh (finiteCutCoreDepth Δ F z hz)) := by
  rw [finiteCutAreaCusp, finiteCut_area_preimage Δ F z hz hf hs hd _
    (subset_closure.trans (finiteCut_core_cusp_support Δ F z hz c))]
  exact area_cuspClassRegionAt _ _ (finiteCutCoreDepth_pos Δ F z hz)
    (finiteCutCoreDepth_lt_quarter Δ F z hz).le c

theorem finiteCutAreaHorocycle_area_zero (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    (finiteCutQuotientSurface Δ hf F hs hd z hz).area
      (finiteCutAreaHorocycle Δ F z hz hf hs hd c) = 0 := by
  rw [finiteCutAreaHorocycle, finiteCut_area_preimage Δ F z hz hf hs hd _
    (frontier_subset_closure.trans (finiteCut_core_cusp_support Δ F z hz c))]
  exact area_frontier_cuspClassRegionAt _ _ (finiteCutCoreDepth_pos Δ F z hz)
    (finiteCutCoreDepth_lt_quarter Δ F z hz) c

/-- The genuine relative frontier in Q is precisely this original horocycle. -/
theorem finiteCutAreaCusp_frontier (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    frontier (finiteCutAreaCusp Δ F z hz hf hs hd c) =
      finiteCutAreaHorocycle Δ F z hz hf hs hd c := by
  have hI : IsOpen (finiteCutAreaCusp Δ F z hz hf hs hd c) :=
    (isOpen_cuspClassRegionAt _ _ _).preimage continuous_subtype_val
  have hsub : cuspClassRegionAt (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) c ⊆
      range (Subtype.val : (finiteCutQuotientSurface Δ hf F hs hd z hz).Point → _) := by
    rw [Subtype.range_coe]
    exact subset_closure.trans (finiteCut_core_cusp_support Δ F z hz c)
  ext p
  rw [hI.frontier_eq]
  change (p ∈ closure (finiteCutAreaCusp Δ F z hz hf hs hd c) ∧
    p.val ∉ cuspClassRegionAt (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) c) ↔ _
  rw [closure_subtype, finiteCutAreaCusp, image_preimage_eq_of_subset hsub]
  rw [finiteCutAreaHorocycle, (isOpen_cuspClassRegionAt _ _ _).frontier_eq]
  rfl

theorem finiteCutAreaCusp_frontier_area_zero (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    (finiteCutQuotientSurface Δ hf F hs hd z hz).area
      (frontier (finiteCutAreaCusp Δ F z hz hf hs hd c)) = 0 := by
  rw [finiteCutAreaCusp_frontier, finiteCutAreaHorocycle_area_zero]

/-- Every point of the full same-e native tail belongs to the original intrinsic piece. -/
theorem finiteCutAreaClosedTail_mem (c : ParabolicCuspClass (pieceGroup Δ F z))
    (p : finiteCutAreaTailSource Δ F z hz c) :
    actualClosedTail (pieceGroup Δ F z) (cuspClassPrimitive _ c).val
      (cuspClassFrame _ c) (cuspClassShift _ c) (cuspClassFrame_form _ c)
      (finiteCutCoreDepth Δ F z hz) p ∈ imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z) := by
  apply finiteCut_core_cusp_support Δ F z hz c
  rw [cuspClassRegionAt_representative]
  apply (range_actualClosedTail (pieceGroup Δ F z) (cuspClassPrimitive _ c).val
    (cuspClassFrame _ c) (cuspClassShift _ c) (cuspClassFrame_form _ c)
    (cuspClassShift_ne_zero _ c) _ (finiteCutCoreDepth_pos Δ F z hz)).subset
  exact mem_range_self p

/-- The full native closed tail at this exact e maps into the same original Q. -/
def finiteCutAreaClosedTail (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    C(finiteCutAreaTailSource Δ F z hz c, (finiteCutQuotientSurface Δ hf F hs hd z hz).Point) where
  toFun p := ⟨actualClosedTail (pieceGroup Δ F z) (cuspClassPrimitive _ c).val
      (cuspClassFrame _ c) (cuspClassShift _ c) (cuspClassFrame_form _ c)
      (finiteCutCoreDepth Δ F z hz) p, finiteCutAreaClosedTail_mem Δ F z hz c p⟩
  continuous_toFun := ((actualClosedTail (pieceGroup Δ F z) (cuspClassPrimitive _ c).val
    (cuspClassFrame _ c) (cuspClassShift _ c) (cuspClassFrame_form _ c)
    (finiteCutCoreDepth Δ F z hz)).continuous).subtype_mk _

@[simp] theorem finiteCutAreaClosedTail_coe (c : ParabolicCuspClass (pieceGroup Δ F z))
    (p : finiteCutAreaTailSource Δ F z hz c) :
    (finiteCutAreaClosedTail Δ F z hz hf hs hd c p).val =
      actualClosedTail (pieceGroup Δ F z) (cuspClassPrimitive _ c).val
        (cuspClassFrame _ c) (cuspClassShift _ c) (cuspClassFrame_form _ c)
        (finiteCutCoreDepth Δ F z hz) p := rfl

theorem finiteCutAreaClosedTail_range (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    range (finiteCutAreaClosedTail Δ F z hz hf hs hd c) =
      Subtype.val ⁻¹' closure (cuspClassRegionAt (pieceGroup Δ F z)
        (finiteCutCoreDepth Δ F z hz) c) := by
  have hr := range_actualClosedTail (pieceGroup Δ F z) (cuspClassPrimitive _ c).val
    (cuspClassFrame _ c) (cuspClassShift _ c) (cuspClassFrame_form _ c)
    (cuspClassShift_ne_zero _ c) _ (finiteCutCoreDepth_pos Δ F z hz)
  rw [cuspClassRegionAt_representative]
  ext p
  constructor
  · rintro ⟨a, rfl⟩
    exact hr.subset (mem_range_self a)
  · intro hp
    obtain ⟨a, ha⟩ := hr.symm.subset hp
    exact ⟨a, Subtype.ext ha⟩

theorem finiteCutAreaClosedTail_isClosedEmbedding (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    IsClosedEmbedding (finiteCutAreaClosedTail Δ F z hz hf hs hd c) := by
  have hh := actualClosedTail_isClosedEmbedding (pieceGroup Δ F z) (cuspClassPrimitive _ c).val
    (cuspClassPrimitive _ c).property (cuspClassFrame _ c) (cuspClassShift _ c)
    (cuspClassFrame_form _ c) (cuspClassShift_ne_zero _ c) _
    (finiteCutCoreDepth_pos Δ F z hz) (finiteCutCoreDepth_lt_quarter Δ F z hz)
  refine ⟨IsEmbedding.of_comp (finiteCutAreaClosedTail Δ F z hz hf hs hd c).continuous
    continuous_subtype_val hh.isEmbedding, ?_⟩
  rw [finiteCutAreaClosedTail_range]
  exact isClosed_closure.preimage continuous_subtype_val

/-- The full signed cylinder and open cusp have identical original area. -/
theorem finiteCutAreaClosedTail_area (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    (finiteCutQuotientSurface Δ hf F hs hd z hz).area
      (range (finiteCutAreaClosedTail Δ F z hz hf hs hd c)) =
        ENNReal.ofReal (2 * Real.sinh (finiteCutCoreDepth Δ F z hz)) := by
  rw [finiteCutAreaClosedTail_range, finiteCut_area_preimage Δ F z hz hf hs hd _
    (finiteCut_core_cusp_support Δ F z hz c)]
  exact area_closure_cuspClassRegionAt _ _ (finiteCutCoreDepth_pos Δ F z hz)
    (finiteCutCoreDepth_lt_quarter Δ F z hz) c

/-- Exact comparison with the original |q|-width strip at |q|/(2*sinh e). -/
theorem finiteCutAreaClosedTail_eq_periodStrip (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    (finiteCutQuotientSurface Δ hf F hs hd z hz).area
      (range (finiteCutAreaClosedTail Δ F z hz hf hs hd c)) =
        volume (cuspPeriodStrip (cuspClassFrame (pieceGroup Δ F z) c)
          (cuspClassShift (pieceGroup Δ F z) c) (finiteCutCoreDepth Δ F z hz)) := by
  rw [finiteCutAreaClosedTail_area, volume_cuspPeriodStrip _ _ _
    (cuspClassShift_ne_zero _ c) (finiteCutCoreDepth_pos Δ F z hz)]

end WP.Geometry.HyperbolicModel.FiniteCut
