import Papers.WP.Proof.Geometry.FiniteCuspDepthTransport
import Papers.WP.Proof.Geometry.ActualFiniteCutCompactCore

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicCusps.DepthTransport

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

/-- A genuine outer collar depth strictly larger than the original core depth. -/
def finiteCutDepthSupport : ℝ := 3 * finiteCutCuspDepth Δ F z hz / 4

theorem finiteCutDepthSupport_bounds :
    0 < finiteCutDepthSupport Δ F z hz ∧
    finiteCutCoreDepth Δ F z hz < finiteCutDepthSupport Δ F z hz ∧
    finiteCutDepthSupport Δ F z hz < finiteCutCuspDepth Δ F z hz ∧
    finiteCutDepthSupport Δ F z hz < 1 / 4 := by
  have hp := finiteCutCuspDepth_pos Δ F z hz
  have hq := finiteCutCuspDepth_lt_quarter Δ F z hz
  have he := finiteCutCoreDepth_le_tail Δ F z hz
  dsimp [finiteCutDepthSupport]
  exact ⟨by positivity, by linarith, by linarith, by linarith⟩

/-- Unlike the older d/2 tail, this true closed outer tail supplies a positive
collar around the cut e, even when e=d/2. -/
theorem finiteCut_depth_support_inside (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    closure (cuspClassRegionAt (pieceGroup Δ F z) (finiteCutDepthSupport Δ F z hz) c) ⊆
      componentOrbitImage Δ F z := by
  let Γ := pieceGroup Δ F z
  let γ := cuspClassPrimitive Γ c
  let P := cuspClassFrame Γ c
  let q := cuspClassShift Γ c
  rw [cuspClassRegionAt_representative]
  change closure (OrbitSurface.projection Γ '' displacementRegion γ.val
    (finiteCutDepthSupport Δ F z hz)) ⊆ _
  rw [closure_cuspRegion Γ γ.val P q (cuspClassFrame_form Γ c)
    (cuspClassShift_ne_zero Γ c) _ (finiteCutDepthSupport_bounds Δ F z hz).1]
  rintro p ⟨x, hx, rfl⟩
  refine ⟨x, (finiteCutCuspRegion_inside Δ F z hz γ.val γ.property.1 γ.property.2.1).2 ?_, rfl⟩
  change dist x ((γ.val : SL(2, ℝ)) • x) < 2 * finiteCutCuspDepth Δ F z hz
  change dist x ((γ.val : SL(2, ℝ)) • x) ≤ 2 * finiteCutDepthSupport Δ F z hz at hx
  linarith [(finiteCutDepthSupport_bounds Δ F z hz).2.2.1]

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))


variable (δ : ℝ) (hδ : 0 < δ) (hδe : δ ≤ (finiteCutCoreDepth Δ F z hz))

/-- The actual ambient intrinsic-orbit map. Its finite cusp instance is derived
from the original ambient Δ finite area, not from whole Γ_U finite area. -/
def finiteCutDepthAmbientHomeomorph : OrbitSurface (pieceGroup Δ F z) ≃ₜ OrbitSurface
    (pieceGroup Δ F z) :=
  let _ := finite_finiteCutCuspClasses Δ F z hz hf
  jointDepthHomeomorph (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) δ (finiteCutDepthSupport
      Δ F z hz) hδ hδe (finiteCutDepthSupport_bounds Δ F z hz).2.1
    (finiteCutDepthSupport_bounds Δ F z hz).2.2.2

theorem finiteCutDepthAmbient_preserves (x : OrbitSurface (pieceGroup Δ F z)) :
    finiteCutDepthAmbientHomeomorph Δ F z hz hf δ hδ hδe x ∈ imageDomain (pieceGroup Δ F z)
        (pieceDomain Δ F z) ↔
      x ∈ imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z) := by
  let _ := finite_finiteCutCuspClasses Δ F z hz hf
  apply jointDepthHomeomorph_preserves_set
  intro c
  exact (finiteCut_depth_support_inside Δ F z hz c).trans (image_mono subset_closure)

/-- A genuine self-homeomorphism of the SAME original (finiteCutQuotientSurface Δ hf F hs hd z
    hz), with continuous inverse. -/
def finiteCutDepthQuotientHomeomorph : (finiteCutQuotientSurface Δ hf F hs hd z hz).Point ≃ₜ
    (finiteCutQuotientSurface Δ hf F hs hd z hz).Point :=
  (finiteCutDepthAmbientHomeomorph Δ F z hz hf δ hδ hδe).subtype
    (fun x => (finiteCutDepthAmbient_preserves Δ F z hz hf δ hδ hδe x).symm)

@[simp] theorem finiteCutDepthQuotientHomeomorph_coe (p : ((finiteCutQuotientSurface Δ hf F hs
    hd z hz)).Point) :
    (finiteCutDepthQuotientHomeomorph Δ F z hz hf hs hd δ hδ hδe p).val =
      finiteCutDepthAmbientHomeomorph Δ F z hz hf δ hδ hδe p.val := rfl

/-- The physical boundary is fixed pointwise, since every moving support lies
in the proved original open component image, hence in the interior of image C. -/
theorem finiteCutDepthQuotientHomeomorph_boundary_fixed (p : ((finiteCutQuotientSurface Δ hf F
    hs hd z hz)).Point)
    (hp : p ∈ boundary (pieceGroup Δ F z) (pieceDomain Δ F z)) :
    finiteCutDepthQuotientHomeomorph Δ F z hz hf hs hd δ hδ hδe p = p := by
  let _ := finite_finiteCutCuspClasses Δ F z hz hf
  apply Subtype.ext
  apply jointDepthHomeomorph_fixed
  intro c hc
  have hU : IsOpen (componentOrbitImage Δ F z) :=
    (OrbitSurface.isOpenQuotientMap_projection (pieceGroup Δ F z)).isOpenMap _
        (cutComponent_open Δ F z)
  have hsub : componentOrbitImage Δ F z ⊆ interior (imageDomain (pieceGroup Δ F z) (pieceDomain
      Δ F z)) :=
    interior_maximal (image_mono subset_closure) hU
  exact disjoint_left.mp disjoint_interior_frontier
    (hsub (finiteCut_depth_support_inside Δ F z hz c (subset_closure hc))) hp

/-- Auxiliary cores are real subsets of the same Q,
    not a new abstract core interface. -/
def finiteCutDepthCore (a : ℝ) : Set (finiteCutQuotientSurface Δ hf F hs hd z hz).Point :=
  Subtype.val ⁻¹' deepParabolicTruncation (pieceGroup Δ F z) a

theorem finiteCutDepthCore_original :
    finiteCutDepthCore Δ F z hz hf hs hd (finiteCutCoreDepth Δ F z hz) = finiteCutCompactCore Δ
        F z hz := by
  apply compl_injective
  rw [finiteCutCompactCore_complement]
  ext p
  exact not_not

/-- Restrict the actual self-homeomorphism using the proved exact core iff. -/
def finiteCutDepthPairHomeomorph :
    finiteCutCompactCore Δ F z hz ≃ₜ finiteCutDepthCore Δ F z hz hf hs hd δ :=
  let _ := finite_finiteCutCuspClasses Δ F z hz hf
  (Homeomorph.setCongr (finiteCutDepthCore_original Δ F z hz hf hs hd).symm).trans
    ((finiteCutDepthQuotientHomeomorph Δ F z hz hf hs hd δ hδ hδe).subtype
      (fun p => (jointDepthHomeomorph_core_iff (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz)
          δ (finiteCutDepthSupport Δ F z hz) hδ hδe
        (finiteCutDepthSupport_bounds Δ F z hz).2.1
        (finiteCutDepthSupport_bounds Δ F z hz).2.2.2 p.val).symm))

/-- Forward and inverse use exactly the same original quotient representative maps. -/
@[simp] theorem finiteCutDepthPairHomeomorph_coe (p : finiteCutCompactCore Δ F z hz) :
    (finiteCutDepthPairHomeomorph Δ F z hz hf hs hd δ hδ hδe p).val.val =
      finiteCutDepthAmbientHomeomorph Δ F z hz hf δ hδ hδe p.val.val := rfl

@[simp] theorem finiteCutDepthPairHomeomorph_symm_coe
    (p : finiteCutDepthCore Δ F z hz hf hs hd δ) :
    ((finiteCutDepthPairHomeomorph Δ F z hz hf hs hd δ hδ hδe).symm p).val.val =
      (finiteCutDepthAmbientHomeomorph Δ F z hz hf δ hδ hδe).symm p.val.val := rfl

theorem finiteCutDepthPairHomeomorph_boundary_fixed
    (p : finiteCutCompactCore Δ F z hz) (hp : p.val ∈ boundary (pieceGroup Δ F z) (pieceDomain Δ
        F z)) :
    (finiteCutDepthPairHomeomorph Δ F z hz hf hs hd δ hδ hδe p).val = p.val :=
  finiteCutDepthQuotientHomeomorph_boundary_fixed Δ F z hz hf hs hd δ hδ hδe p.val hp

include hδ hδe in
/-- Auxiliary depth cores are truly compact by the constructed homeomorphism. -/
theorem finiteCutDepthCore_compact : IsCompact (finiteCutDepthCore Δ F z hz hf hs hd δ) := by
  let _ : CompactSpace (finiteCutCompactCore Δ F z hz) :=
    isCompact_iff_compactSpace.mp (finiteCutCompactCore_compact Δ F z hz hf hs hd)
  have : CompactSpace (finiteCutDepthCore Δ F z hz hf hs hd δ) :=
    (finiteCutDepthPairHomeomorph Δ F z hz hf hs hd δ hδ hδe).compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

/-- Original signed horocycles at any auxiliary depth land in the same (finiteCutQuotientSurface
    Δ hf F hs hd z hz) and
in exactly that depth's core; no new cusp label or collar field is postulated. -/
def finiteCutDepthHorocycle (a : ℝ) (ha : 0 < a) (hae : a ≤ (finiteCutCoreDepth Δ F z hz))
    (c : ParabolicCuspClass (pieceGroup Δ F z)) : C(AddCircle (cuspClassShift (pieceGroup Δ F z)
        c), (finiteCutQuotientSurface Δ hf F hs hd z hz).Point) where
  toFun u :=
    let r : AddCircle (cuspClassShift (pieceGroup Δ F z) c) × Ici (cuspCutHeight (cuspClassShift
        (pieceGroup Δ F z) c) (finiteCutDepthSupport Δ F z hz)) :=
      (u, ⟨cuspCutHeight (cuspClassShift (pieceGroup Δ F z) c) a,
        (cuspCutHeight_strictAnti _ (cuspClassShift_ne_zero (pieceGroup Δ F z) c) ha
          (hae.trans_lt (finiteCutDepthSupport_bounds Δ F z hz).2.1)).le⟩)
    ⟨actualClosedTail (pieceGroup Δ F z) (cuspClassPrimitive (pieceGroup Δ F z) c).val
        (cuspClassFrame (pieceGroup Δ F z) c)
      (cuspClassShift (pieceGroup Δ F z) c) (cuspClassFrame_form (pieceGroup Δ F z) c)
          (finiteCutDepthSupport Δ F z hz) r,
      image_mono subset_closure (finiteCut_depth_support_inside Δ F z hz c (by
        rw [cuspClassRegionAt_representative]
        exact (range_actualClosedTail (pieceGroup Δ F z) _ _ _ _ (cuspClassShift_ne_zero
            (pieceGroup Δ F z) c) (finiteCutDepthSupport Δ F z hz)
          (finiteCutDepthSupport_bounds Δ F z hz).1).subset ⟨r, rfl⟩))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (actualCylinderInclusion (pieceGroup Δ F z) (cuspClassPrimitive (pieceGroup Δ F z)
        c).val (cuspClassFrame (pieceGroup Δ F z) c)
      (cuspClassShift (pieceGroup Δ F z) c) (cuspClassFrame_form (pieceGroup Δ F z)
          c)).continuous.comp
      (continuous_id.prodMk continuous_const)

@[simp] theorem finiteCutDepthHorocycle_coe (a : ℝ) (ha : 0 < a) (hae : a ≤ (finiteCutCoreDepth
    Δ F z hz))
    (c : ParabolicCuspClass (pieceGroup Δ F z)) (u : AddCircle (cuspClassShift (pieceGroup Δ F
        z) c)) :
    (finiteCutDepthHorocycle Δ F z hz hf hs hd a ha hae c u).val =
      actualHorocycle (pieceGroup Δ F z) (cuspClassPrimitive (pieceGroup Δ F z) c).val
          (cuspClassFrame (pieceGroup Δ F z) c)
        (cuspClassShift (pieceGroup Δ F z) c) (cuspClassFrame_form (pieceGroup Δ F z) c) a u := rfl

theorem finiteCutDepthHorocycle_mem (a : ℝ) (ha : 0 < a) (hae : a ≤ (finiteCutCoreDepth Δ F z hz))
    (c : ParabolicCuspClass (pieceGroup Δ F z)) (u : AddCircle (cuspClassShift (pieceGroup Δ F
        z) c)) :
    finiteCutDepthHorocycle Δ F z hz hf hs hd a ha hae c u ∈
      finiteCutDepthCore Δ F z hz hf hs hd a := by
  apply (actualCylinderInclusion_mem_core_iff (pieceGroup Δ F z) (cuspClassPrimitive (pieceGroup
      Δ F z) c).val
    (cuspClassPrimitive (pieceGroup Δ F z) c).property (cuspClassFrame (pieceGroup Δ F z) c)
        (cuspClassShift (pieceGroup Δ F z) c)
    (cuspClassFrame_form (pieceGroup Δ F z) c) (cuspClassShift_ne_zero (pieceGroup Δ F z) c) a ha
    (hae.trans_lt (finiteCutCoreDepth_lt_quarter Δ F z hz))
    (u, cuspCutHeight (cuspClassShift (pieceGroup Δ F z) c) a)
    (cuspCutHeight_strictAnti _ (cuspClassShift_ne_zero (pieceGroup Δ F z) c) ha
      (hae.trans_lt (finiteCutCoreDepth_lt_quarter Δ F z hz)))).mpr le_rfl

/-- The SAME self-homeomorphism sends each original signed cut-circle point
exactly to the deeper one, preserving its circular coordinate. -/
theorem finiteCutDepthQuotientHomeomorph_horocycle
    (c : ParabolicCuspClass (pieceGroup Δ F z)) (u : AddCircle (cuspClassShift (pieceGroup Δ F
        z) c)) :
    finiteCutDepthQuotientHomeomorph Δ F z hz hf hs hd δ hδ hδe
      (finiteCutDepthHorocycle Δ F z hz hf hs hd (finiteCutCoreDepth Δ F z hz)
          (finiteCutCoreDepth_pos Δ F z hz)
        le_rfl c u) =
      finiteCutDepthHorocycle Δ F z hz hf hs hd δ hδ hδe c u := by
  apply Subtype.ext
  have hB := cuspCutHeight_strictAnti (cuspClassShift (pieceGroup Δ F z) c)
      (cuspClassShift_ne_zero (pieceGroup Δ F z) c)
    (finiteCutCoreDepth_pos Δ F z hz) (finiteCutDepthSupport_bounds Δ F z hz).2.1
  let r : AddCircle (cuspClassShift (pieceGroup Δ F z) c) × Ici (cuspCutHeight (cuspClassShift
      (pieceGroup Δ F z) c) (finiteCutDepthSupport Δ F z hz)) :=
    (u, ⟨cuspCutHeight (cuspClassShift (pieceGroup Δ F z) c) (finiteCutCoreDepth Δ F z hz), hB.le⟩)
  let _ := finite_finiteCutCuspClasses Δ F z hz hf
  have hh := jointDepthHomeomorph_apply_tail (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) δ
      (finiteCutDepthSupport Δ F z hz) hδ hδe
    (finiteCutDepthSupport_bounds Δ F z hz).2.1
    (finiteCutDepthSupport_bounds Δ F z hz).2.2.2 c r
  rw [rayScale_cut _ _ _ hB] at hh
  exact hh

/-- Inverse triangle for the very same chosen map, not a separately existing pair. -/
theorem finiteCutDepthQuotientHomeomorph_symm_horocycle
    (c : ParabolicCuspClass (pieceGroup Δ F z)) (u : AddCircle (cuspClassShift (pieceGroup Δ F
        z) c)) :
    (finiteCutDepthQuotientHomeomorph Δ F z hz hf hs hd δ hδ hδe).symm
      (finiteCutDepthHorocycle Δ F z hz hf hs hd δ hδ hδe c u) =
      finiteCutDepthHorocycle Δ F z hz hf hs hd (finiteCutCoreDepth Δ F z hz)
          (finiteCutCoreDepth_pos Δ F z hz)
        le_rfl c u := by
  apply (finiteCutDepthQuotientHomeomorph Δ F z hz hf hs hd δ hδ hδe).injective
  rw [Homeomorph.apply_symm_apply, finiteCutDepthQuotientHomeomorph_horocycle]

/-- Physical boundary points belong to every auxiliary core in the stated range. -/
theorem finiteCut_physical_mem_depthCore (a : ℝ) (hae : a ≤ finiteCutCoreDepth Δ F z hz)
    (p : (finiteCutQuotientSurface Δ hf F hs hd z hz).Point)
    (hp : p ∈ boundary (pieceGroup Δ F z) (pieceDomain Δ F z)) :
    p ∈ finiteCutDepthCore Δ F z hz hf hs hd a := by
  intro hthin
  rw [parabolicThinPart_eq_cuspClassRegions] at hthin
  obtain ⟨c, hc⟩ := mem_iUnion.mp hthin
  have hu := classRegion_mono (pieceGroup Δ F z) a (finiteCutDepthSupport Δ F z hz)
    (hae.trans (finiteCutDepthSupport_bounds Δ F z hz).2.1.le) c hc
  have hU : IsOpen (componentOrbitImage Δ F z) :=
    (OrbitSurface.isOpenQuotientMap_projection (pieceGroup Δ F z)).isOpenMap _
      (cutComponent_open Δ F z)
  have hsub : componentOrbitImage Δ F z ⊆
      interior (imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z)) :=
    interior_maximal (image_mono subset_closure) hU
  exact disjoint_left.mp disjoint_interior_frontier
    (hsub (finiteCut_depth_support_inside Δ F z hz c (subset_closure hu))) hp

/-- This is the triangle on the restricted original-core homeomorphism itself. -/
theorem finiteCutDepthPairHomeomorph_horocycle
    (c : ParabolicCuspClass (pieceGroup Δ F z))
    (u : AddCircle (cuspClassShift (pieceGroup Δ F z) c)) :
    finiteCutDepthPairHomeomorph Δ F z hz hf hs hd δ hδ hδe
      ⟨finiteCutDepthHorocycle Δ F z hz hf hs hd (finiteCutCoreDepth Δ F z hz)
        (finiteCutCoreDepth_pos Δ F z hz) le_rfl c u, by
        rw [← finiteCutDepthCore_original Δ F z hz hf hs hd]
        exact finiteCutDepthHorocycle_mem Δ F z hz hf hs hd (finiteCutCoreDepth Δ F z hz)
          (finiteCutCoreDepth_pos Δ F z hz) le_rfl c u⟩ =
      ⟨finiteCutDepthHorocycle Δ F z hz hf hs hd δ hδ hδe c u,
        finiteCutDepthHorocycle_mem Δ F z hz hf hs hd δ hδ hδe c u⟩ := by
  apply Subtype.ext
  exact finiteCutDepthQuotientHomeomorph_horocycle Δ F z hz hf hs hd δ hδ hδe c u

/-- The inverse of that SAME restricted homeomorphism has the inverse triangle. -/
theorem finiteCutDepthPairHomeomorph_symm_horocycle
    (c : ParabolicCuspClass (pieceGroup Δ F z))
    (u : AddCircle (cuspClassShift (pieceGroup Δ F z) c)) :
    (finiteCutDepthPairHomeomorph Δ F z hz hf hs hd δ hδ hδe).symm
      ⟨finiteCutDepthHorocycle Δ F z hz hf hs hd δ hδ hδe c u,
        finiteCutDepthHorocycle_mem Δ F z hz hf hs hd δ hδ hδe c u⟩ =
      ⟨finiteCutDepthHorocycle Δ F z hz hf hs hd (finiteCutCoreDepth Δ F z hz)
        (finiteCutCoreDepth_pos Δ F z hz) le_rfl c u, by
        rw [← finiteCutDepthCore_original Δ F z hz hf hs hd]
        exact finiteCutDepthHorocycle_mem Δ F z hz hf hs hd (finiteCutCoreDepth Δ F z hz)
          (finiteCutCoreDepth_pos Δ F z hz) le_rfl c u⟩ := by
  apply (finiteCutDepthPairHomeomorph Δ F z hz hf hs hd δ hδ hδe).injective
  rw [Homeomorph.apply_symm_apply, finiteCutDepthPairHomeomorph_horocycle]

end WP.Geometry.HyperbolicModel.FiniteCut
