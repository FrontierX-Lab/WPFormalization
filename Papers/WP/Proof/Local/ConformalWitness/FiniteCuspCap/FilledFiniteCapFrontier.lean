import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.FilledCutInclusion
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Catalogue
import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualTrimmedPrimitiveCollars
import Papers.WP.Proof.Critical.PantsClusterJordan
import Papers.WP.Proof.Local.CutPairInterior.Trace

/-! Filling the intrinsic finite side retains exactly its physical
geodesic boundary. Every new cusp center is interior in the real filling. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Local.ConformalWitness.FiniteCuspCap

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.CuspPuncturedDisk

variable (K : Subgroup SL(2, ℝ)) [DiscreteTopology K] [IsCancelSMul K ℍ]
  (C : Set ℍ) (hInv : Invariant K C) (hClosed : IsClosed C) (hConv : GeodesicallyConvex C)
  (hGeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
  (hB : IsCompact (boundary K C)) (hFinite : OrbitSurface.area K (imageDomain K C) ≠ ⊤)

local notation "D" => imageDomain K C
local notation "F" => (oldPoint K '' D ∪ AddedCenters K : Set (FilledPoint K))

include hInv hClosed hConv hGeo ho hB hFinite in
theorem actual_finite_convex_cap_center_mem_interior (c : ParabolicCuspClass K) :
    newPoint K c ∈ interior F := by
  obtain ⟨d,hd,hdfill,_,_,hCusp⟩ :=
    actual_finite_convex_cap_deep_truncation K C hInv hClosed hConv hGeo o ho hB hFinite
  let a := cuspDiskRadius d
  have ha := cuspDiskRadius_strictMono hd hdfill
  let B := {v : FillDisk | ‖v.val‖ < a}
  have hOpen : IsOpen B := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  let w : FillDisk := ⟨0, by simpa only [norm_zero] using cuspDiskRadius_pos fillCut⟩
  have hw : w ∈ B := by simpa only [B,w,norm_zero,mem_ofPred_eq] using cuspDiskRadius_pos d
  have hC : centerChart K c w = newPoint K c := by simp [centerChart,w]
  have hBsub : centerChart K c '' B ⊆
      range (closedCenterDisk K c a ha) := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨⟨v.val,hv.le⟩,rfl⟩
  have hD : range (closedCenterDisk K c a ha) ⊆ F := by
    rw [range_closedCenterDisk_at_depth K c d hd hdfill]
    apply union_subset
    · exact (image_mono ((hCusp c).trans interior_subset)).trans subset_union_left
    · intro z hz
      rcases mem_singleton_iff.mp hz with rfl
      exact Or.inr ⟨c,rfl⟩
  have hSub := interior_maximal (hBsub.trans hD)
    ((centerChart_isOpenEmbedding K c).isOpenMap _ hOpen)
  exact hSub ⟨w,hw,hC⟩

include hInv hClosed hConv hGeo ho hB hFinite in
/-- The actual cusp completion has as frontier only the physical old
geodesic boundary. Added centers are in the genuine interior. -/
theorem actual_finite_convex_cap_filling_frontier_eq :
    frontier F = oldPoint K '' frontier D := by
  have hPre : oldPoint K ⁻¹' F = D := by
    ext q
    constructor
    · rintro (⟨p,hp,h⟩ | ⟨c,h⟩)
      · exact (Sum.inl.inj h) ▸ hp
      · cases h
    · exact fun h => Or.inl (mem_image_of_mem _ h)
  have hFront : oldPoint K ⁻¹' frontier F = frontier D := by
    rw [(oldPoint_isOpenEmbedding K).isOpenMap.preimage_frontier_eq_frontier_preimage
      (continuous_oldPoint K), hPre]
  ext p
  cases p with
  | inl x =>
    change x ∈ oldPoint K ⁻¹' frontier F ↔ oldPoint K x ∈ oldPoint K '' frontier D
    rw [hFront,(oldPoint_isOpenEmbedding K).injective.mem_set_image]
  | inr c =>
    change newPoint K c ∈ frontier F ↔ newPoint K c ∈ oldPoint K '' frontier D
    have hC := actual_finite_convex_cap_center_mem_interior K C hInv hClosed hConv hGeo o ho hB hFinite c
    exact ⟨fun h => (h.2 hC).elim, fun ⟨x,_,h⟩ => by cases h⟩

section SimpleWaist

open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Stage1.CompactCoreBoundary WP.V5.Stage1.FermiCollar
open WP.V5.Local.CutPairInterior WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.External.ShortLoopStraighteningGeometry WP.Critical.PantsCluster

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (c : Classes.Primitive Γ) (z : ℍ)
  (hz : OrbitSurface.projection Γ z ∉ Classes.trace Γ c)
  (hs : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
    (Ico 0 (Classes.length Γ c)))

local notation "J" => pieceGroup Γ (singleton c : Finset (Classes.Primitive Γ)) z
local notation "C₀" => pieceDomain Γ (singleton c : Finset (Classes.Primitive Γ)) z
local notation "U" => imageDomain J C₀
local notation "T" => Classes.trace Γ c

include hz hs in
/-- An actual side of a separating simple waist remains embedded up to
its physical boundary in the original quotient. -/
theorem actual_separating_waist_piece_ambient_injOn
    (y : OrbitSurface Γ) (hy : y ∉ T)
    (hSep : connectedComponentIn Tᶜ (OrbitSurface.projection Γ z) ≠
      connectedComponentIn Tᶜ y) :
    InjOn (ambientMap Γ {c} z) U := by
  rintro p ⟨a, ha, rfl⟩ q ⟨b, hb, rfl⟩ he
  rw [ambientMap_project, ambientMap_project] at he
  obtain ⟨δ, hδ, hAct⟩ := (separate_waist_closed_lift_projection_fiber
    Γ c hs z y hz hy hSep a b ha hb).mp he
  let δJ : J := ⟨δ.val, Subgroup.mem_map.mpr ⟨δ, hδ, rfl⟩⟩
  exact (OrbitSurface.projection_eq_iff J a b).mpr ⟨δJ, hAct⟩
include hz hs in
/-- The intrinsic side has one physical boundary component, parametrized
by the once-traversed original separating simple waist. -/
theorem actual_separating_waist_piece_boundary_circle
    (y : OrbitSurface Γ) (hy : y ∉ T)
    (hSep : connectedComponentIn Tᶜ (OrbitSurface.projection Γ z) ≠
      connectedComponentIn Tᶜ y) :
    Nonempty (LoopCircle ≃ₜ boundary J C₀) := by
  classical
  let hCut := singleton_waist_cutOpen Γ c z hz
  have hSimple : ∀ d ∈ ({c} : Finset (Classes.Primitive Γ)),
      InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ d).axis)
        (Ico 0 (Classes.length Γ d)) := by
    intro d hd
    simpa only [Finset.mem_singleton.mp hd] using hs
  have hDis : ∀ d ∈ ({c} : Finset (Classes.Primitive Γ)), ∀ e ∈
      ({c} : Finset (Classes.Primitive Γ)), d ≠ e →
        Disjoint (Classes.trace Γ d) (Classes.trace Γ e) := by
    intro d hd e he hne
    exact (hne ((Finset.mem_singleton.mp hd).trans (Finset.mem_singleton.mp he).symm)).elim
  have hTrace : cutTrace Γ {c} = T := by ext p; simp [cutTrace]
  have hInv := pieceDomain_invariant Γ {c} z
  have hClosed := pieceDomain_closed Γ {c} z
  have hCB := actual_cut_side_boundary_compact Γ {c} z hCut hSimple hDis
  have hAmbient : ambientMap Γ {c} z '' frontier U = T := by
    rw [← projected_frontier_eq J C₀ hInv, image_image]
    simp only [ambientMap_project]
    rw [← RegionCompletion.frontier_ambientComponentImage Γ {c} z hCut hSimple hDis,
      actual_cut_component_image_eq Γ {c} z hCut, hTrace]
    exact (actual_separating_waist_sides Γ c hs (OrbitSurface.projection Γ z) y hz hy hSep).2.1.1
  have hOldInj := actual_separating_waist_piece_ambient_injOn Γ c z hz hs y hy hSep
  let g : frontier U → OrbitSurface Γ := fun p => ambientMap Γ {c} z p
  have hgC : Continuous g := (ambientMap_continuous Γ {c} z).comp continuous_subtype_val
  have hgI : Function.Injective g := by
    intro a b hab
    let h := (imageDomain_closed J C₀ hInv hClosed).frontier_subset
    exact Subtype.ext (hOldInj (h a.property) (h b.property) hab)
  let : CompactSpace (boundary J C₀) := isCompact_iff_compactSpace.mp hCB
  let : CompactSpace (frontier U) := (boundaryAmbientHomeomorph J C₀ hInv hClosed).compactSpace
  have hgR : range g = T := by
    rw [← hAmbient]
    ext p
    exact ⟨fun ⟨q, hq⟩ => ⟨q.val, q.property, hq⟩,
      fun ⟨q, hq, he⟩ => ⟨⟨q, hq⟩, he⟩⟩
  let eOld : frontier U ≃ₜ T :=
    (hgC.isClosedEmbedding hgI).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hgR)
  let u := Classes.representative Γ c
  let f := FreeLoops.primitiveLoop Γ u
  have hfS : f.Simple := primitiveLoop_simple_of_period_inj Γ u hs
  have hfR : range f.circleMap = T := by
    rw [loop_circleMap_range_eq_trace, originalPrimitiveLoop_trace_class, Classes.class_representative]
  let eCircle : LoopCircle ≃ₜ T :=
    (simple_loop_circleMap_embedding f hfS).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hfR)
  exact ⟨eCircle.trans (eOld.symm.trans (boundaryAmbientHomeomorph J C₀ hInv hClosed).symm)⟩

include hz hs in
/-- In the intrinsic finite-side completion, the only physical boundary
is the original separating simple waist, once traversed. -/
theorem actual_separating_filled_cap_frontier_circle
    (y : OrbitSurface Γ) (hy : y ∉ T)
    (hSep : connectedComponentIn Tᶜ (OrbitSurface.projection Γ z) ≠
      connectedComponentIn Tᶜ y)
    (hFin : OrbitSurface.area Γ (connectedComponentIn Tᶜ (OrbitSurface.projection Γ z)) ≠ ⊤) :
    Nonempty (LoopCircle ≃ₜ
      frontier (oldPoint J '' U ∪ AddedCenters J : Set (FilledPoint J))) := by
  classical
  let hCut := singleton_waist_cutOpen Γ c z hz
  have hSimple : ∀ d ∈ ({c} : Finset (Classes.Primitive Γ)),
      InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ d).axis)
        (Ico 0 (Classes.length Γ d)) := by
    intro d hd
    simpa only [Finset.mem_singleton.mp hd] using hs
  have hDis : ∀ d ∈ ({c} : Finset (Classes.Primitive Γ)), ∀ e ∈
      ({c} : Finset (Classes.Primitive Γ)), d ≠ e →
        Disjoint (Classes.trace Γ d) (Classes.trace Γ e) := by
    intro d hd e he hne
    exact (hne ((Finset.mem_singleton.mp hd).trans (Finset.mem_singleton.mp he).symm)).elim
  have hTrace : cutTrace Γ {c} = T := by ext p; simp [cutTrace]
  have hInv := pieceDomain_invariant Γ {c} z
  have hClosed := pieceDomain_closed Γ {c} z
  have hCB := actual_cut_side_boundary_compact Γ {c} z hCut hSimple hDis
  have hFinU : OrbitSurface.area J U ≠ ⊤ := by
    rw [actual_cut_closed_component_area_eq Γ {c} z hCut, hTrace]
    exact hFin
  obtain ⟨eCircle⟩ := actual_separating_waist_piece_boundary_circle Γ c z hz hs y hy hSep
  let eOld := boundaryAmbientHomeomorph J C₀ hInv hClosed
  have hNew := actual_finite_convex_cap_filling_frontier_eq J C₀ hInv hClosed
    (pieceDomain_geodesicallyConvex Γ {c} z)
    (pieceDomain_locallyGeodesicBoundary Γ {c} hSimple hDis z hCut) z
    ((pieceDomain_interior_eq_component Γ {c} z hCut).symm ▸ mem_connectedComponentIn hCut)
    hCB hFinU
  let eFill : frontier U ≃ₜ frontier (oldPoint J '' U ∪ AddedCenters J : Set (FilledPoint J)) :=
    ((oldPoint_isOpenEmbedding J).isEmbedding.homeomorphImage _).trans
      (Homeomorph.setCongr hNew.symm)
  exact ⟨eCircle.trans (eOld.trans eFill)⟩

end SimpleWaist

end WP.V5.Local.ConformalWitness.FiniteCuspCap
