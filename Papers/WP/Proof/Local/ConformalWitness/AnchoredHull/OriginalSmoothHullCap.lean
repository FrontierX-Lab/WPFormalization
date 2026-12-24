import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalDomainWallMatching
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeBoundaryHullCap
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DomainRegularPerimeter

/-! The (X.5) hull estimates on the original smooth domain. The original
old frontier is matched using its own monodromy, and the finite-cap
conclusion needs only the finite side of an actual visible simple waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
open Set MeasureTheory Filter

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge FreeLoops
open WP.External.ShortLoopStraighteningGeometry
open WP.Critical.ShortConfiguration WP.Critical.ShortConfiguration.ClosedLoop
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1 WP.V5.Stage1.CyclicMetric
open WP.V5.Stage1.CompactCoreBoundary WP.V5.Stage1.CorePI1 WP.V5.Stage1.SubsurfaceCandidate

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
  (Ω : Set (OrbitSurface l.group)) [PathConnectedSpace Ω] (x : ℍ)

local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l
local notation "H" => componentGroup l.group Ω x
local notation "HK" => componentGroup_le l.group Ω x
local instance : DiscreteTopology H := SubgroupLoops.discrete_of_le H l.group HK
local instance : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H l.group HK
local notation "G" => originalDomainPSLGroup Γ l Ω x
local notation "C" => CoreCover.coreDomain G
local notation "Y" => SubgroupLoops.inclusion H l.group HK '' imageDomain H C
local notation "P" => (Measure.hausdorffMeasure 1 : Measure (OrbitSurface l.group))
local notation "π" => OrbitSurface.projection l.group

private theorem original_wall_matching_of_signed_boundary
    (hΩ : IsOpen Ω) (hx : π x ∈ Ω) (hCompact : IsCompact (closure Ω))
    (hSigned : HasTopologicalSignedBoundary Ω)
    (hNear : ∀ p ∈ frontier Ω, ∀ V₀ ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V))
    (hFG : Subgroup.FG G) (hNonElem : ¬ IsCyclic G) :
    ∃ (hInv : Invariant H C) (hGeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary H C)),
      let hc := CoreCover.coreDomain_closed G
      ∃ f : Fin (boundaryClasses H C hInv hc hGeo hB).card → ClosedLoop (OrbitSurface l.group),
        (∀ i, (f i).Simple ∧ (f i).trace ⊆ frontier Ω ∧
          (ClosedLoop.postcompose
            (primitiveLoop H (Classes.representative H (actualCoreBoundaryClass H C hInv hc hGeo hB i)))
            (SubgroupLoops.inclusion H l.group HK)).UnorientedFreelyHomotopic (f i)) ∧
        Pairwise (fun i j => Disjoint (f i).trace (f j).trace) := by
  let g := originalDomainCoherentLift Γ l Ω x
  let : DiscreteTopology G := DiscreteTopology.of_subset
    (inferInstance : DiscreteTopology Γ) (originalDomainPSLGroup_le Γ l Ω x)
  let : IsCancelSMul G ℍ := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    intro a z ha
    let e := Subgroup.inclusion (originalDomainPSLGroup_le Γ l Ω x)
    apply Subgroup.inclusion_injective (originalDomainPSLGroup_le Γ l Ω x)
    rw [map_one]
    exact IsCancelSMul.eq_one_of_smul (g := e a) (x := z) ha
  have hNonH : ¬ IsCyclic H := fun h => by
    let : IsCyclic g.group := h
    exact hNonElem (isCyclic_of_surjective g.equivalence g.equivalence.surjective)
  have hInv : Invariant H C := FGCore.core_invariant G g
  have hc := CoreCover.coreDomain_closed G
  obtain ⟨⟨o,ho⟩, hGeo, hArea, hFrontier⟩ :=
    StrongFGCore.Classical.finitelyGenerated_core_geometry G g hFG hNonElem
  have hB := boundary_compact_of_projected_frontier H C hInv hc hFrontier
  have hProj := projected_frontier_eq H C hInv ▸ hFrontier
  let eQ := actualCorePrimitiveCircleSystem H C hInv hc hGeo hB
  obtain ⟨f,hf,hd⟩ := actual_original_domain_wall_loop_matching_of_signed_boundary l.group Ω x C
    hΩ hx hCompact hSigned hNear hNonH hInv hc (CoreCover.coreDomain_convex G) hGeo hArea hProj hB o ho _ eQ
  refine ⟨hInv,hGeo,hB,f,fun i => ⟨(hf i).1, (hf i).2.1, ?_⟩,hd⟩
  have h := (hf i).2.2
  change (ClosedLoop.postcompose
    (ClosedLoop.postcompose (boundaryCircleLoop (actualCorePrimitiveCircleSystem H C hInv hc hGeo hB) i)
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Space H C, OrbitSurface H)))
    (SubgroupLoops.inclusion H l.group HK)).UnorientedFreelyHomotopic (f i) at h
  rw [actualCorePrimitiveCircleSystem_loop H C hInv hc hGeo hB i] at h
  exact h

/-- Both deterministic inequalities of the original convex-hull step hold
on the one original ambient surface and its precompact smooth domain. -/
theorem actual_original_smooth_hull_area_perimeter
    (hΩ : IsOpen Ω) (hx : π x ∈ Ω) (hCompact : IsCompact (closure Ω))
    (hSmooth : HasNativeSmoothBoundary l.group Ω) (hNonElem : ¬ IsCyclic G) :
    OrbitSurface.area l.group (Ω \ Y) ≤ P (frontier Ω) ∧
      P (frontier Y) ≤ P (frontier Ω) := by
  let hNear := actual_smooth_domain_preconnected_boundary_slices l.group Ω hSmooth
  have hFG := originalDomainPSLGroup_fg Γ l Ω x hΩ hx hCompact hNear
  have hFinite : OrbitSurface.area l.group Ω ≠ ⊤ :=
    ne_top_of_le_ne_top hCompact.measure_lt_top.ne (measure_mono subset_closure)
  obtain ⟨hInv,hGeo,hB,f,hf,hd⟩ :=
    original_wall_matching_of_signed_boundary Γ l Ω x hΩ hx hCompact
      (actual_smooth_domain_signed_boundary l.group Ω hSmooth) hNear hFG hNonElem
  exact ⟨actual_original_axes_hull_exterior_area_le_frontier Γ l Ω x hΩ hx hNear hFinite
      (actual_smooth_domain_upstairs_frontier_locally_finite l.group Ω hSmooth) hFG hNonElem,
    actual_original_hull_perimeter_from_native_boundary_matching Γ l Ω x hInv hGeo hB hFG hNonElem f hf hd⟩

/-- The original area and length bounds of (X.5) on the actual ambient
surface. Its one statistical premise is the finite-side conclusion of
X.1, used only for the actual simple convex-hull waists. -/
theorem actual_original_smooth_hull_cap_bounds
    (hInfinite : OrbitSurface.area l.group univ = ⊤)
    (hΩ : IsOpen Ω) (hx : π x ∈ Ω) (hCompact : IsCompact (closure Ω))
    (hSmooth : HasNativeSmoothBoundary l.group Ω) (hNonElem : ¬ IsCyclic G)
    (hFiniteSide : ∀ c : Classes.Primitive l.group,
      Classes.trace l.group c ⊆ π '' frontier C →
      (frontier Y ∩ Classes.trace l.group c).Nonempty →
      InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
      ∃ z ∉ Classes.trace l.group c,
        OrbitSurface.area l.group (connectedComponentIn (Classes.trace l.group c)ᶜ z) ≠ ⊤) :
    P (frontier Y) ≤ P (frontier Ω) ∧
    ∃ c : Classes.Primitive l.group, ∃ p ∈ interior Y, p ∉ Classes.trace l.group c ∧
      let A := closure (connectedComponentIn (Classes.trace l.group c)ᶜ p)
      OrbitSurface.area l.group A ≠ ⊤ ∧ Y ⊆ A ∧ frontier A = Classes.trace l.group c ∧
      (P (frontier A)).toReal ≤ (P (frontier Ω)).toReal ∧
      (OrbitSurface.area l.group Ω).toReal - (P (frontier Ω)).toReal ≤
        (OrbitSurface.area l.group A).toReal := by
  let hNear := actual_smooth_domain_preconnected_boundary_slices l.group Ω hSmooth
  have hFG := originalDomainPSLGroup_fg Γ l Ω x hΩ hx hCompact hNear
  have hFinite : OrbitSurface.area l.group Ω ≠ ⊤ :=
    ne_top_of_le_ne_top hCompact.measure_lt_top.ne (measure_mono subset_closure)
  have hPerimeter := (actual_precompact_smooth_domain_perimeter_finite l.group Ω hCompact hSmooth).ne
  have hLocal := actual_smooth_domain_upstairs_frontier_locally_finite l.group Ω hSmooth
  obtain ⟨hInv,hGeo,hB,f,hf,hd⟩ :=
    original_wall_matching_of_signed_boundary Γ l Ω x hΩ hx hCompact
      (actual_smooth_domain_signed_boundary l.group Ω hSmooth) hNear hFG hNonElem
  exact actual_original_hull_cap_bounds_from_native_boundary_matching Γ l Ω x hInv hGeo hB
    hInfinite hΩ hx hNear hFinite hPerimeter hLocal hFG hNonElem
    (fun c hSimple => hFiniteSide c.val c.property.1 c.property.2 hSimple) f hf hd

/-- A transverse anchored union keeps its physical boundary and has
the actual outer cap of (X.5). The selected original simple waist is
retained for the bad-cap comparison in (X.6). -/
theorem actual_original_transverse_union_hull_cap_bounds_of_finite_sides
    (D K : Set (OrbitSurface l.group)) (hUnion : Ω = D ∪ K)
    (hInfinite : OrbitSurface.area l.group univ = ⊤)
    (hD : IsOpen D) (hK : IsOpen K) (hx : π x ∈ Ω)
    (hDCompact : IsCompact (closure D)) (hKCompact : IsCompact (closure K))
    (hDSmooth : HasNativeSmoothBoundary l.group D) (hKSmooth : HasNativeSmoothBoundary l.group K)
    (hCross : NativeBoundariesTransverse l.group D K)
    (hNonElem : ¬ IsCyclic G)
    (hFiniteSide : ∀ c : Classes.Primitive l.group,
      Classes.trace l.group c ⊆ π '' frontier C →
      (frontier Y ∩ Classes.trace l.group c).Nonempty →
      InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
      ∃ z ∉ Classes.trace l.group c,
        OrbitSurface.area l.group (connectedComponentIn (Classes.trace l.group c)ᶜ z) ≠ ⊤) :
    P (frontier Y) ≤ P (frontier Ω) ∧
    ∃ c : Classes.Primitive l.group,
      InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) ∧
      ∃ p ∈ interior Y, p ∉ Classes.trace l.group c ∧
      let A := closure (connectedComponentIn (Classes.trace l.group c)ᶜ p)
      OrbitSurface.area l.group A ≠ ⊤ ∧ Y ⊆ A ∧ frontier A = Classes.trace l.group c ∧
      (P (frontier A)).toReal ≤ (P (frontier Ω)).toReal ∧
      (OrbitSurface.area l.group Ω).toReal - (P (frontier Ω)).toReal ≤
        (OrbitSurface.area l.group A).toReal := by
  subst Ω
  have hΩ := hD.union hK
  have hSigned := actual_transverse_domain_union_signed_boundary l.group D K
    hD hK hDSmooth hKSmooth hCross
  have hNear := actual_transverse_domain_union_preconnected_boundary_slices l.group D K
    hD hK hDSmooth hKSmooth hCross
  have hCompact : IsCompact (closure (D ∪ K)) := by
    rw [closure_union]
    exact hDCompact.union hKCompact
  have hFinite : OrbitSurface.area l.group (D ∪ K) ≠ ⊤ :=
    ne_top_of_le_ne_top hCompact.measure_lt_top.ne (measure_mono subset_closure)
  have hPerimeter := (actual_precompact_smooth_domain_union_perimeter_le l.group D K
    hDCompact hKCompact hDSmooth hKSmooth).1.ne
  have hLocal := actual_smooth_domain_union_upstairs_frontier_locally_finite l.group D K
    hDSmooth hKSmooth
  have hFG := originalDomainPSLGroup_fg Γ l (D ∪ K) x hΩ hx hCompact hNear
  obtain ⟨hInv,hGeo,hB,f,hf,hd⟩ :=
    original_wall_matching_of_signed_boundary Γ l (D ∪ K) x hΩ hx hCompact hSigned hNear hFG hNonElem
  exact actual_original_hull_cap_bounds_from_native_boundary_matching_with_simple Γ l (D ∪ K) x
    hInv hGeo hB hInfinite hΩ hx hNear hFinite hPerimeter hLocal hFG hNonElem
    (fun c hs => hFiniteSide c.val c.property.1 c.property.2 hs) f hf hd

end WP.V5.Local.ConformalWitness.AnchoredHull
