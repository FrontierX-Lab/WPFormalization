import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.CorePrimitiveCircles
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalBoundaryLoopPromotion
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalHullCapBound

/-! The original peripheral matching on the native core supplies the
perimeter charge for the actual projected hull in (X.5). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
open Set MeasureTheory Filter

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FreeLoops
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1 WP.V5.Stage1.CyclicMetric
open WP.V5.Stage1.CompactCoreBoundary

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
  (Ω : Set (OrbitSurface l.group)) (x : ℍ)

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

local notation "hc" => CoreCover.coreDomain_closed G
local notation "VisibleWalls" => Subtype (fun c : Classes.Primitive l.group =>
  Set.Subset (Classes.trace l.group c) (OrbitSurface.projection l.group '' frontier C) ∧
    Set.Nonempty (Set.inter (frontier Y) (Classes.trace l.group c)))

/-- The finite catalogue of visible ambient hull walls remembers the
actual index of each wall in the old native frontier. -/
theorem actual_original_hull_frontier_indices_from_native_boundaries
    (hInv : Invariant H C) (hGeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary H C))
    (hFG : Subgroup.FG G) (hNonElem : ¬IsCyclic G)
    (f : Fin (boundaryClasses H C hInv (hc) hGeo hB).card → ClosedLoop (OrbitSurface l.group))
    (hf : ∀ i, (f i).Simple ∧ (f i).trace ⊆ frontier Ω ∧
      (WP.Critical.ShortConfiguration.ClosedLoop.postcompose
        (primitiveLoop H (Classes.representative H (actualCoreBoundaryClass H C hInv (hc) hGeo hB i)))
        (SubgroupLoops.inclusion H l.group HK)).UnorientedFreelyHomotopic (f i))
    (hd : Pairwise fun i j => Disjoint (f i).trace (f j).trace) :
    ∃ F : Finset (Classes.Primitive l.group),
      frontier Y = (⋃ c ∈ F, Classes.trace l.group c) ∧
      (∀ c : ↥F, Classes.trace l.group c.val ⊆ OrbitSurface.projection l.group '' frontier C ∧
        (frontier Y ∩ Classes.trace l.group c.val).Nonempty) ∧
      ∃ q : ↥F ↪ Fin (boundaryClasses H C hInv (hc) hGeo hB).card,
        ∀ c, (primitiveLoop l.group (Classes.representative l.group c.val)).UnorientedFreelyHomotopic
          (f (q c)) := by
  classical
  let N := boundaryClasses H C hInv (hc) hGeo hB
  let cNative := actualCoreBoundaryClass H C hInv (hc) hGeo hB
  let u (i : Fin (N).card) := Classes.representative H (cNative i)
  choose v hAxis hPeriod hNative using fun i =>
    ambient_primitive_axis_of_native_old_boundary H l.group HK (u i) (f i)
      (hf i).1 (hf i).2.2
  let p (i : Fin (N).card) := Classes.classOf l.group (v i)
  have hTrace (i : Fin (N).card) :
      Classes.trace l.group (p i) = OrbitSurface.projection l.group '' range (u i).axis := by
    rw [Classes.trace_classOf, hAxis i]
  have hHom (i : Fin (N).card) :
      (primitiveLoop l.group (Classes.representative l.group (p i))).UnorientedFreelyHomotopic (f i) :=
    unorientedFreelyHomotopic_trans _ _ _
      ((primitiveLoop_unorientedFreelyHomotopic_iff l.group _ _).mpr
        (Classes.class_representative l.group (p i))) (hNative i)
  let B := Finset.univ.image p
  let q (c : ↥B) : Fin (N).card := (Finset.mem_image.mp c.property).choose
  have hq (c : ↥B) : p (q c) = c.val := (Finset.mem_image.mp c.property).choose_spec.2
  have hqi : Function.Injective q := fun c d he =>
    Subtype.ext ((hq c).symm.trans ((congrArg p he).trans (hq d)))
  have hNativeUnion : (⋃ i : Fin (N).card, Classes.trace H (cNative i)) = frontier (imageDomain H C) := by
    rw [← boundaryClasses_union H C hInv hc hGeo hB]
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion₂.mpr ⟨cNative i, actualCoreBoundaryClass_mem H C hInv hc hGeo hB i, hi⟩
    · intro hz
      obtain ⟨c, hc', hz'⟩ := mem_iUnion₂.mp hz
      let i := (N).equivFin ⟨c,hc'⟩
      have he : cNative i = c := congrArg Subtype.val ((N).equivFin.symm_apply_apply ⟨c,hc'⟩)
      exact mem_iUnion.mpr ⟨i, he.symm ▸ hz'⟩
  let j := SubgroupLoops.inclusion H l.group HK
  have hMapTrace (i : Fin (N).card) :
      j '' Classes.trace H (cNative i) = Classes.trace l.group (p i) := by
    rw [hTrace i]
    change j '' (OrbitSurface.projection H '' range (u i).axis) = _
    rw [image_image]
    rfl
  have hUnion : (⋃ c ∈ B, Classes.trace l.group c) = OrbitSurface.projection l.group '' frontier C := by
    calc
      _ = j '' (⋃ i : Fin (N).card, Classes.trace H (cNative i)) := by
        ext z
        constructor
        · intro hz
          obtain ⟨c, hcb, hzc⟩ := mem_iUnion₂.mp hz
          let d : ↥B := ⟨c,hcb⟩
          have h : z ∈ j '' Classes.trace H (cNative (q d)) := by
            rw [hMapTrace, hq d]
            exact hzc
          obtain ⟨y, hy, rfl⟩ := h
          exact ⟨y, mem_iUnion.mpr ⟨q d, hy⟩, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨i, hi⟩ := mem_iUnion.mp hy
          exact mem_iUnion₂.mpr ⟨p i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
            hMapTrace i ▸ mem_image_of_mem j hi⟩
      _ = _ := by
        rw [hNativeUnion, ← WP.V5.Stage1.CompactCoreBoundary.projected_frontier_eq H C hInv, image_image]
        rfl
  have hCover : frontier Y ⊆ ⋃ c ∈ B, Classes.trace l.group c := by
    obtain ⟨B', hU', hCov'⟩ := actual_original_projected_axes_hull_wall_catalogue Γ l Ω x hFG hNonElem
    rwa [hUnion, ← hU']
  have hWall (c : Classes.Primitive l.group) (hcb : c ∈ B) :
      Classes.trace l.group c ⊆ OrbitSurface.projection l.group '' frontier C := by
    rw [← hUnion]
    exact fun z hz => mem_iUnion₂.mpr ⟨c,hcb,hz⟩
  have hIn (c : Classes.Primitive l.group) (hcb : c ∈ B) :
      Classes.trace l.group c ⊆ Y := by
    rw [original_projected_axes_hull_eq Γ l Ω x]
    exact (hWall c hcb).trans (image_mono (hc).frontier_subset)
  have hOld (c : ↥B) :
      (primitiveLoop l.group (Classes.representative l.group c.val)).UnorientedFreelyHomotopic
        (f (q c)) := hq c ▸ hHom (q c)
  have hSimple (c : Classes.Primitive l.group) (hcb : c ∈ B) :
      InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c)) :=
    primitiveClass_simple_representative l.group c _ (hf (q ⟨c,hcb⟩)).1 (hOld ⟨c,hcb⟩)
  have hDisj (c : Classes.Primitive l.group) (hcb : c ∈ B) (d : Classes.Primitive l.group)
      (hdb : d ∈ B) (hne : c ≠ d) : Disjoint (Classes.trace l.group c) (Classes.trace l.group d) :=
    primitiveClass_traces_disjoint_of_ne l.group c d hne _ _
      (hf (q ⟨c,hcb⟩)).1 (hf (q ⟨d,hdb⟩)).1 (hOld ⟨c,hcb⟩) (hOld ⟨d,hdb⟩)
      (hd (fun he => hne (congrArg Subtype.val (hqi he))))
  let F := B.filter (fun c => (frontier Y ∩ Classes.trace l.group c).Nonempty)
  have hClosed := (actual_original_projected_axes_hull_regular Γ l Ω x hFG hNonElem).1
  have hVisible := actual_frontier_eq_visible_geodesic_traces l.group Y hClosed B hCover hIn hSimple hDisj
  let embed (c : ↥F) : ↥B := ⟨c.val, (Finset.mem_filter.mp c.property).1⟩
  have hembed : Function.Injective embed := fun c d he => Subtype.ext (congrArg (fun z : ↥B => z.val) he)
  exact ⟨F, hVisible,
    fun c => ⟨hWall c.val (embed c).property, (Finset.mem_filter.mp c.property).2⟩,
    ⟨q ∘ embed, hqi.comp hembed⟩, fun c => hOld (embed c)⟩

/-- The old native boundary matching produces an exact finite catalogue
of the original ambient hull frontier and its disjoint old boundary loops. -/
theorem actual_original_hull_frontier_matching_from_native_boundaries
    (hInv : Invariant H C) (hGeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary H C))
    (hFG : Subgroup.FG G) (hNonElem : ¬IsCyclic G)
    (f : Fin (boundaryClasses H C hInv (hc) hGeo hB).card → ClosedLoop (OrbitSurface l.group))
    (hf : ∀ i, (f i).Simple ∧ (f i).trace ⊆ frontier Ω ∧
      (WP.Critical.ShortConfiguration.ClosedLoop.postcompose
        (primitiveLoop H (Classes.representative H (actualCoreBoundaryClass H C hInv (hc) hGeo hB i)))
        (SubgroupLoops.inclusion H l.group HK)).UnorientedFreelyHomotopic (f i))
    (hd : Pairwise fun i j => Disjoint (f i).trace (f j).trace) :
    ∃ F : Finset (Classes.Primitive l.group),
      frontier Y = (⋃ c ∈ F, Classes.trace l.group c) ∧
      (∀ c : ↥F, Classes.trace l.group c.val ⊆ OrbitSurface.projection l.group '' frontier C ∧
        (frontier Y ∩ Classes.trace l.group c.val).Nonempty) ∧
      ∃ g : ↥F → ClosedLoop (OrbitSurface l.group),
        (∀ c, (g c).Simple ∧ (g c).trace ⊆ frontier Ω ∧
          (primitiveLoop l.group (Classes.representative l.group c.val)).UnorientedFreelyHomotopic (g c)) ∧
        Pairwise fun c d => Disjoint (g c).trace (g d).trace := by
  obtain ⟨F, hTrace, hWalls, q, hq⟩ :=
    actual_original_hull_frontier_indices_from_native_boundaries Γ l Ω x hInv hGeo hB
      hFG hNonElem f hf hd
  exact ⟨F, hTrace, hWalls, f ∘ q,
    fun i => ⟨(hf (q i)).1, (hf (q i)).2.1, hq i⟩,
    fun _ _ h => hd (q.injective.ne h)⟩

/-- The original hull perimeter decreases under straightening regardless
of whether the ambient geodesic walls bound finite sides. -/
theorem actual_original_hull_perimeter_from_native_boundary_matching
    (hInv : Invariant H C) (hGeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary H C))
    (hFG : Subgroup.FG G) (hNonElem : ¬IsCyclic G)
    (f : Fin (boundaryClasses H C hInv (hc) hGeo hB).card → ClosedLoop (OrbitSurface l.group))
    (hf : ∀ i, (f i).Simple ∧ (f i).trace ⊆ frontier Ω ∧
      (WP.Critical.ShortConfiguration.ClosedLoop.postcompose
        (primitiveLoop H (Classes.representative H (actualCoreBoundaryClass H C hInv (hc) hGeo hB i)))
        (SubgroupLoops.inclusion H l.group HK)).UnorientedFreelyHomotopic (f i))
    (hd : Pairwise fun i j => Disjoint (f i).trace (f j).trace) :
    P (frontier Y) ≤ P (frontier Ω) := by
  obtain ⟨F, hTrace, _, g, hg, hDisjoint⟩ :=
    actual_original_hull_frontier_matching_from_native_boundaries Γ l Ω x hInv hGeo hB
      hFG hNonElem f hf hd
  exact actual_original_hull_perimeter_from_frontier_matching Γ l Ω x F hTrace g hg hDisjoint

/-- Match the original native wall classes to the old perimeter and derive
both inequalities of (X.5). Native walls projecting to the same original
primitive class are counted once. The original finite-side condition is
used only for walls visible on the ambient frontier. -/
theorem actual_original_hull_cap_bounds_from_native_boundary_matching_with_simple [PathConnectedSpace Ω]
    (hInv : Invariant H C) (hGeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary H C))
    (hInfinite : OrbitSurface.area l.group univ = ⊤)
    (hΩ : IsOpen Ω) (hx : OrbitSurface.projection l.group x ∈ Ω)
    (hNear : ∀ q ∈ frontier Ω, ∀ V₀ ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V))
    (hFinite : OrbitSurface.area l.group Ω ≠ ⊤) (hPerimeter : P (frontier Ω) ≠ ⊤)
    (hLocal : ∀ K : Set ℍ, IsCompact K → (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier (OrbitSurface.projection l.group ⁻¹' Ω) ∩ K) < ⊤)
    (hFG : Subgroup.FG G) (hNonElem : ¬IsCyclic G)
    (hFiniteSide : ∀ c : VisibleWalls,
      InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c.val).axis)
        (Ico 0 (Classes.length l.group c.val)) →
      ∃ z ∉ Classes.trace l.group c.val,
        OrbitSurface.area l.group (connectedComponentIn (Classes.trace l.group c.val)ᶜ z) ≠ ⊤)
    (f : Fin (boundaryClasses H C hInv (hc) hGeo hB).card → ClosedLoop (OrbitSurface l.group))
    (hf : ∀ i, (f i).Simple ∧ (f i).trace ⊆ frontier Ω ∧
      (WP.Critical.ShortConfiguration.ClosedLoop.postcompose
        (primitiveLoop H (Classes.representative H (actualCoreBoundaryClass H C hInv (hc) hGeo hB i)))
        (SubgroupLoops.inclusion H l.group HK)).UnorientedFreelyHomotopic (f i))
    (hd : Pairwise fun i j => Disjoint (f i).trace (f j).trace) :
    P (frontier Y) ≤ P (frontier Ω) ∧
    ∃ c : Classes.Primitive l.group,
      InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c)) ∧
      ∃ p ∈ interior Y, p ∉ Classes.trace l.group c ∧
      let A := closure (connectedComponentIn (Classes.trace l.group c)ᶜ p)
      OrbitSurface.area l.group A ≠ ⊤ ∧ Y ⊆ A ∧ frontier A = Classes.trace l.group c ∧
      (P (frontier A)).toReal ≤ (P (frontier Ω)).toReal ∧
      (OrbitSurface.area l.group Ω).toReal - (P (frontier Ω)).toReal ≤
        (OrbitSurface.area l.group A).toReal := by
  obtain ⟨F, hTrace, hWalls, g, hg, hDisjoint⟩ :=
    actual_original_hull_frontier_matching_from_native_boundaries Γ l Ω x hInv hGeo hB
      hFG hNonElem f hf hd
  exact actual_original_hull_cap_bounds_from_frontier_matching_with_simple Γ l Ω x
    hInfinite hΩ hx hNear hFinite hPerimeter hLocal hFG hNonElem F hTrace
    (fun c => hFiniteSide ⟨c.val, hWalls c⟩
      (primitiveClass_simple_representative l.group c.val (g c) (hg c).1 (hg c).2.2))
    g hg hDisjoint

/-- Original cap bounds from the wall matching on the same native core. -/
theorem actual_original_hull_cap_bounds_from_native_boundary_matching [PathConnectedSpace Ω]
    (hInv : Invariant H C) (hGeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary H C))
    (hInfinite : OrbitSurface.area l.group univ = ⊤)
    (hΩ : IsOpen Ω) (hx : OrbitSurface.projection l.group x ∈ Ω)
    (hNear : ∀ q ∈ frontier Ω, ∀ V₀ ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V))
    (hFinite : OrbitSurface.area l.group Ω ≠ ⊤) (hPerimeter : P (frontier Ω) ≠ ⊤)
    (hLocal : ∀ K : Set ℍ, IsCompact K → (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier (OrbitSurface.projection l.group ⁻¹' Ω) ∩ K) < ⊤)
    (hFG : Subgroup.FG G) (hNonElem : ¬IsCyclic G)
    (hFiniteSide : ∀ c : VisibleWalls,
      InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c.val).axis)
        (Ico 0 (Classes.length l.group c.val)) →
      ∃ z ∉ Classes.trace l.group c.val,
        OrbitSurface.area l.group (connectedComponentIn (Classes.trace l.group c.val)ᶜ z) ≠ ⊤)
    (f : Fin (boundaryClasses H C hInv (hc) hGeo hB).card → ClosedLoop (OrbitSurface l.group))
    (hf : ∀ i, (f i).Simple ∧ (f i).trace ⊆ frontier Ω ∧
      (WP.Critical.ShortConfiguration.ClosedLoop.postcompose
        (primitiveLoop H (Classes.representative H (actualCoreBoundaryClass H C hInv (hc) hGeo hB i)))
        (SubgroupLoops.inclusion H l.group HK)).UnorientedFreelyHomotopic (f i))
    (hd : Pairwise fun i j => Disjoint (f i).trace (f j).trace) :
    P (frontier Y) ≤ P (frontier Ω) ∧
    ∃ c : Classes.Primitive l.group, ∃ p ∈ interior Y, p ∉ Classes.trace l.group c ∧
      let A := closure (connectedComponentIn (Classes.trace l.group c)ᶜ p)
      OrbitSurface.area l.group A ≠ ⊤ ∧ Y ⊆ A ∧ frontier A = Classes.trace l.group c ∧
      (P (frontier A)).toReal ≤ (P (frontier Ω)).toReal ∧
      (OrbitSurface.area l.group Ω).toReal - (P (frontier Ω)).toReal ≤
        (OrbitSurface.area l.group A).toReal := by
  obtain ⟨hP, c, _, hCap⟩ :=
    actual_original_hull_cap_bounds_from_native_boundary_matching_with_simple Γ l Ω x
      hInv hGeo hB hInfinite hΩ hx hNear hFinite hPerimeter hLocal hFG hNonElem hFiniteSide f hf hd
  exact ⟨hP, c, hCap⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
