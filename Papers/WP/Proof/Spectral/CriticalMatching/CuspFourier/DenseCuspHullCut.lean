import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalSmoothHullCap
import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.ActualCutSideDouble
import Papers.WP.Proof.Topology.ActualMarkedCutAreaEuler

/-! The non-elementary hull of the original R.2 comparison domain is
one actual closed finite-cut chamber in the original ambient quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Stage1.CyclicMetric WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.ConformalWitness.AnchoredHull WP.V5.Local.ConformalWitness.FiniteCuspCap

private theorem closed_set_interior_eq_cut_component {X : Type*} [TopologicalSpace X]
    {Y : Set X} (hY : IsClosed Y) (hConn : IsConnected (interior Y))
    {p : X} (hp : p ∈ interior Y) :
    interior Y = connectedComponentIn (frontier Y)ᶜ p := by
  have hSub : interior Y ⊆ (frontier Y)ᶜ := fun _ hx h => h.2 hx
  apply Subset.antisymm (hConn.isPreconnected.subset_connectedComponentIn hp hSub)
  have hCover : connectedComponentIn (frontier Y)ᶜ p ⊆ interior Y ∪ Yᶜ := by
    rw [← hY.isOpen_compl.interior_eq, ← compl_frontier_eq_union_interior]
    exact connectedComponentIn_subset _ _
  exact (isPreconnected_connectedComponentIn.subset_or_subset isOpen_interior hY.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hCover).resolve_right
    (fun h => h (mem_connectedComponentIn (hSub hp)) (interior_subset hp))

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)

local instance hullCutLiftDiscrete : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance hullCutLiftFree : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l

local notation "Q" => OrbitSurface l.group
local notation "π" => OrbitSurface.projection l.group

/-- The literal projected convex hull is the ambient image of one genuine
finite cut component. Its area is the area of that component's original
intrinsic piece. The hull loss bound uses this very same piece. -/
theorem actual_original_hull_is_closed_cut_piece
    (D : Set Q) (x : ℍ) (hx : π x ∈ D) (hD : IsOpen D) (hConn : IsConnected D)
    (hCompact : IsCompact (closure D)) (hSmooth : HasNativeSmoothBoundary l.group D)
    (hNon : ¬ IsCyclic (componentGroup l.group D x)) :
    let Y := π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l D x)
    ∃ (F : Finset (Classes.Primitive l.group)) (z : ℍ) (_hz : z ∈ cutOpen l.group F),
      (∀ c ∈ F, InjOn (π ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c))) ∧
      (∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d)) ∧
      frontier Y = cutTrace l.group F ∧
      interior Y = ambientComponentImage l.group F z ∧
      Y = π '' pieceDomain l.group F z ∧
      OrbitSurface.area l.group Y =
        OrbitSurface.area (pieceGroup l.group F z) (imageDomain (pieceGroup l.group F z) (pieceDomain l.group F z)) ∧
      OrbitSurface.area l.group D ≤ OrbitSurface.area l.group Y +
        (Measure.hausdorffMeasure 1 : Measure Q) (frontier D) := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace Q :=
    (OrbitSurface.isOpenQuotientMap_projection l.group).isQuotientMap.locallyPathConnectedSpace
  let : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp
    (hD.isConnected_iff_isPathConnected.mp hConn)
  let G := originalDomainPSLGroup Γ l D x
  let Y := π '' CoreCover.coreDomain G
  let Y₀ := SubgroupLoops.inclusion (componentGroup l.group D x) l.group
    (componentGroup_le l.group D x) '' imageDomain (componentGroup l.group D x) (CoreCover.coreDomain G)
  have hY₀ : Y₀ = Y := original_projected_axes_hull_eq Γ l D x
  have hNonPSL : ¬ IsCyclic G := by
    intro h
    let : IsCyclic G := h
    apply hNon
    let e := (originalDomainCoherentLift Γ l D x).equivalence
    exact isCyclic_of_surjective e.symm e.symm.surjective
  have hNear := actual_smooth_domain_preconnected_boundary_slices l.group D hSmooth
  have hFG := originalDomainPSLGroup_fg Γ l D x hD hx hCompact hNear
  have hReg := actual_original_projected_axes_hull_regular Γ l D x hFG hNonPSL
  have hMulti := actual_original_projected_axes_hull_frontier_multicurve Γ l D x hD hx hFG hNonPSL
  change IsClosed Y₀ ∧ closure (interior Y₀) = Y₀ ∧ IsConnected (interior Y₀) at hReg
  rw [hY₀] at hReg
  obtain ⟨hClosed, hClosure, hYConn⟩ := hReg
  obtain ⟨F, hFront, _, hs, hd⟩ := hMulti
  change frontier Y₀ = _ at hFront
  rw [hY₀] at hFront
  have hCut : frontier Y = cutTrace l.group F := by
    rw [hFront]
    ext p
    change _ ↔ ∃ c ∈ F, p ∈ Classes.trace l.group c
    constructor
    · intro h
      obtain ⟨c, hc⟩ := mem_iUnion.mp h
      obtain ⟨hF, hp⟩ := mem_iUnion.mp hc
      exact ⟨c, hF, hp⟩
    · rintro ⟨c, hc, hp⟩
      exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, hp⟩⟩
  obtain ⟨p, hp⟩ := hYConn.nonempty
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective l.group p
  have hz : z ∈ cutOpen l.group F := by
    change π z ∉ cutTrace l.group F
    rw [← hCut]
    exact fun h => h.2 hp
  have hComp : interior Y = connectedComponentIn (cutTrace l.group F)ᶜ (π z) := by
    rw [← hCut]
    exact closed_set_interior_eq_cut_component hClosed hYConn hp
  have hOpenImage : interior Y = ambientComponentImage l.group F z :=
    hComp.trans (actual_cut_component_image_eq l.group F z hz).symm
  have hClosedImage : Y = π '' pieceDomain l.group F z := by
    rw [← hClosure, hOpenImage, RegionCompletion.closure_ambientComponentImage l.group F z hz hs hd]
  have hNull : OrbitSurface.area l.group (frontier Y) = 0 := by
    rw [hCut]
    exact MarkedCut.cutTrace_area_zero l.group F
  have hArea : OrbitSurface.area l.group (interior Y) = OrbitSurface.area l.group Y := by
    have h := measure_sdiff_null' (s₁ := Y)
      (measure_mono_null (μ := OrbitSurface.area l.group) inter_subset_right hNull)
    have he : Y \ frontier Y = interior Y :=
      (congrArg (fun S => S \ frontier Y) hClosed.closure_eq.symm).trans (closure_sdiff_frontier Y)
    rwa [he] at h
  have hAreaY := hArea.symm.trans (congrArg (OrbitSurface.area l.group) hComp)
  have hAreaD : OrbitSurface.area l.group D ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hCompact.measure_lt_top).ne
  have hLocal := actual_smooth_domain_upstairs_frontier_locally_finite l.group D hSmooth
  have hOut : OrbitSurface.area l.group (D \ Y) ≤
      (Measure.hausdorffMeasure 1 : Measure Q) (frontier D) := by
    rw [← hY₀]
    exact actual_original_axes_hull_exterior_area_le_frontier Γ l D x hD hx hNear hAreaD hLocal hFG hNonPSL
  refine ⟨F, z, hz, hs, hd, hCut, hOpenImage, hClosedImage,
    hAreaY.trans (actual_cut_closed_component_area_eq l.group F z hz).symm, ?_⟩
  have hSub : D ⊆ Y ∪ (D \ Y) := fun q hq => by
    by_cases h : q ∈ Y
    · exact Or.inl h
    · exact Or.inr ⟨hq, h⟩
  exact (measure_mono hSub).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl hOut))

end WP.V5.Stage1.DenseCuspZero
