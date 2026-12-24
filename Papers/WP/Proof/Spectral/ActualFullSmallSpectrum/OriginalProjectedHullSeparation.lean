import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.OriginalHullInteriorSeparation
import Papers.WP.Proof.Spectral.ActualCuspSubquarter.SmoothEigenspan
import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.OriginalHullArea

/-! Distinct actual sign-domain components have disjoint interiors after
projecting their canonical convex hulls to the original surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Local WP.V5.Local.ConformalWitness.AnchoredHull
open WP.V5.Stage1 WP.V5.Stage1.CyclicMetric

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l
local notation "π" => OrbitSurface.projection l.group

/-- For a smooth relatively compact noncyclic original domain, the finitely
many ambient projections of its upstairs hull walls have area zero. -/
theorem actual_original_projected_upstairs_frontier_area_zero
    (D : Set (OrbitSurface l.group)) (x : ℍ) (hx : π x ∈ D)
    (hD : IsOpen D) (hConn : IsConnected D) (hCompact : IsCompact (closure D))
    (hSmooth : HasNativeSmoothBoundary l.group D)
    (hNon : ¬ IsCyclic (componentGroup l.group D x)) :
    OrbitSurface.area l.group (π '' frontier (CoreCover.coreDomain (originalDomainPSLGroup Γ l D x))) = 0 := by
  let : LocallyPathConnectedSpace (OrbitSurface l.group) :=
    (OrbitSurface.isOpenQuotientMap_projection l.group).isQuotientMap.locallyPathConnectedSpace
  let : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp
    (hD.isConnected_iff_isPathConnected.mp hConn)
  let G := originalDomainPSLGroup Γ l D x
  have hNonPSL : ¬ IsCyclic G := by
    intro h
    let : IsCyclic G := h
    apply hNon
    let e := (originalDomainCoherentLift Γ l D x).equivalence
    exact isCyclic_of_surjective e.symm e.symm.surjective
  have hNear := actual_smooth_domain_preconnected_boundary_slices l.group D hSmooth
  have hFG := originalDomainPSLGroup_fg Γ l D x hD hx hCompact hNear
  obtain ⟨F, hWall, _⟩ := actual_original_projected_axes_hull_wall_catalogue Γ l D x hFG hNonPSL
  rw [← hWall]
  convert MarkedCut.cutTrace_area_zero l.group F using 2
  ext p
  simp only [mem_iUnion, cutTrace, mem_setOf_eq, exists_prop]

/-- Two disjoint original relatively compact connected smooth noncyclic
domains have convex core carriers with disjoint projected interiors. -/
theorem actual_projected_original_hull_interiors_disjoint
    {U V : Set (OrbitSurface l.group)} (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (x y : ℍ) (hx : π x ∈ U) (hy : π y ∈ V)
    (hUC : IsConnected U) (hVC : IsConnected V)
    (hUK : IsCompact (closure U)) (hVK : IsCompact (closure V))
    (hUS : HasNativeSmoothBoundary l.group U) (hVS : HasNativeSmoothBoundary l.group V)
    (hUN : ¬ IsCyclic (componentGroup l.group U x)) (hVN : ¬ IsCyclic (componentGroup l.group V y)) :
    Disjoint (interior (π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l U x)))
      (interior (π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l V y))) := by
  let C := CoreCover.coreDomain (originalDomainPSLGroup Γ l U x)
  let D := CoreCover.coreDomain (originalDomainPSLGroup Γ l V y)
  let O := interior (π '' C) ∩ interior (π '' D)
  let N := π '' frontier C ∪ π '' frontier D
  let μ := OrbitSurface.area l.group
  have hO : IsOpen O := isOpen_interior.inter isOpen_interior
  let : μ.IsOpenPosMeasure := WP.V5.Task2.CriticalMoving.ActualOperator.actual_surfaceArea_isOpenPosMeasure l.group
  have hNC := actual_original_projected_upstairs_frontier_area_zero Γ l U x hx hU hUC hUK hUS hUN
  have hND := actual_original_projected_upstairs_frontier_area_zero Γ l V y hy hV hVC hVK hVS hVN
  have hN : μ N = 0 := measure_union_null hNC hND
  by_contra h
  have hNE : O.Nonempty := Set.not_disjoint_iff_nonempty_inter.mp h
  have hDiff : (O \ N).Nonempty := by
    by_contra! hE
    exact (hO.measure_pos μ hNE).ne' (measure_mono_null (sdiff_eq_empty.mp hE) hN)
  obtain ⟨p, hp, hpN⟩ := hDiff
  obtain ⟨a, ha, haP⟩ := interior_subset hp.1
  obtain ⟨b, hb, hbP⟩ := interior_subset hp.2
  have haI : a ∈ interior C := by
    have hF : a ∉ frontier C := fun h => hpN (Or.inl ⟨a,h,haP⟩)
    exact (closure_sdiff_frontier C) ▸ (show a ∈ closure C \ frontier C from ⟨subset_closure ha,hF⟩)
  have hbI : b ∈ interior D := by
    have hF : b ∉ frontier D := fun h => hpN (Or.inr ⟨b,h,hbP⟩)
    exact (closure_sdiff_frontier D) ▸ (show b ∈ closure D \ frontier D from ⟨subset_closure hb,hF⟩)
  obtain ⟨g, hg⟩ := (OrbitSurface.projection_eq_iff l.group b a).mp (hbP.trans haP.symm)
  exact Set.disjoint_left.mp (actual_original_core_interiors_disjoint_translated Γ l hU hV hd x y hx hy g)
    haI ⟨b,hbI,hg⟩

end WP.V5.Spectral.Classical
