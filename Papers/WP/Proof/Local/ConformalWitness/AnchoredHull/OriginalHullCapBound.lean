import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.ProjectedClosedHull
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalOuterCap
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.BoundaryStraightening
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DomainRegularSlices
import Papers.WP.Proof.Geometry.HyperbolicSimpleRepresentativeInvariant
import Papers.WP.Proof.Geometry.HyperbolicDisjointRepresentatives

/-! The original (X.5) inequalities once the projected hull's physical
boundary and its relation to the original boundary loops are realized. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FreeLoops
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1 WP.V5.Stage1.CyclicMetric

private theorem subgroup_quotient_area_image_le
    (H K : Subgroup SL(2, ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    [DiscreteTopology K] [IsCancelSMul K ℍ] (hHK : H ≤ K)
    (S : Set (OrbitSurface H)) (hS : MeasurableSet S)
    (hImage : MeasurableSet (SubgroupLoops.inclusion H K hHK '' S)) :
    OrbitSurface.area K (SubgroupLoops.inclusion H K hHK '' S) ≤ OrbitSurface.area H S := by
  let W := OrbitSurface.projection H ⁻¹' S ∩ OrbitSurface.fundamentalDomain H
  have hCover : OrbitSurface.projection H '' W = S := by
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact hw.1
    · intro q hq
      have h := show q ∈ OrbitSurface.projection H '' OrbitSurface.fundamentalDomain H by
        rw [OrbitSurface.image_fundamentalDomain]
        exact mem_univ q
      obtain ⟨w, hw, rfl⟩ := h
      exact ⟨w, ⟨hq, hw⟩, rfl⟩
  have hImg : SubgroupLoops.inclusion H K hHK '' S = OrbitSurface.projection K '' W := by
    rw [← hCover, image_image]
    rfl
  rw [hImg] at hImage ⊢
  rw [OrbitSurface.area_apply H hS, OrbitSurface.area_apply K hImage,
    OrbitSurface.preimage_image_projection, Set.iUnion_inter]
  exact (measure_iUnion_le _).trans_eq ((OrbitSurface.isFundamentalDomain K).measure_eq_tsum W).symm

/-- Taking the physical image of an actual subgroup region cannot
increase its hyperbolic area, even where sheets overlap. -/
theorem actual_subgroup_quotient_area_image_le
    (H K : Subgroup SL(2, ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    [DiscreteTopology K] [IsCancelSMul K ℍ] (hHK : H ≤ K)
    (S : Set (OrbitSurface H)) (hS : MeasurableSet S)
    (hImage : MeasurableSet (SubgroupLoops.inclusion H K hHK '' S)) :
    OrbitSurface.area K (SubgroupLoops.inclusion H K hHK '' S) ≤ OrbitSurface.area H S :=
  subgroup_quotient_area_image_le H K hHK S hS hImage


variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
  (Ω : Set (OrbitSurface l.group)) (x : ℍ)

local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l
local notation "H" => componentGroup l.group Ω x
local notation "G" => originalDomainPSLGroup Γ l Ω x
local notation "C" => CoreCover.coreDomain G
local notation "Y" => SubgroupLoops.inclusion H l.group (componentGroup_le l.group Ω x) '' imageDomain H C
local notation "P" => (Measure.hausdorffMeasure 1 : Measure (OrbitSurface l.group))

/-- Exact area and perimeter of the cap selected in (X.5), conditional on
the literal embedded boundary realization of the projected original hull
and the original free-homotopy identification of its waists. -/
theorem actual_original_hull_cap_bounds [PathConnectedSpace Ω]
    (hInfinite : OrbitSurface.area l.group univ = ⊤)
    (hΩ : IsOpen Ω) (hx : OrbitSurface.projection l.group x ∈ Ω)
    (hNear : ∀ q ∈ frontier Ω, ∀ V₀ ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V))
    (hFinite : OrbitSurface.area l.group Ω ≠ ⊤) (hPerimeter : P (frontier Ω) ≠ ⊤)
    (hLocal : ∀ K : Set ℍ, IsCompact K → (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier (OrbitSurface.projection l.group ⁻¹' Ω) ∩ K) < ⊤)
    (hFG : Subgroup.FG G) (hNonElem : ¬IsCyclic G)
    {k : ℕ} (c : Fin k → Classes.Primitive l.group)
    (hSimple : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (c i)).axis)
      (Ico 0 (Classes.length l.group (c i))))
    (hTraces : frontier Y = ⋃ i, Classes.trace l.group (c i))
    (hDisjoint : Pairwise fun i j => Disjoint (Classes.trace l.group (c i)) (Classes.trace l.group (c j)))
    (hFiniteSide : ∀ i, ∃ z ∉ Classes.trace l.group (c i),
      OrbitSurface.area l.group (connectedComponentIn (Classes.trace l.group (c i))ᶜ z) ≠ ⊤)
    (hOriginalLoops : ∀ i, ∃ f : ClosedLoop (OrbitSurface l.group),
      InjOn f.map (Ico (0 : unitInterval) 1) ∧ range f.map ⊆ frontier Ω ∧
      (primitiveLoop l.group (Classes.representative l.group (c i))).UnorientedFreelyHomotopic f) :
    ∃ i : Fin k, ∃ p ∈ interior Y, p ∉ Classes.trace l.group (c i) ∧
      let A := closure (connectedComponentIn (Classes.trace l.group (c i))ᶜ p)
      OrbitSurface.area l.group A ≠ ⊤ ∧ Y ⊆ A ∧ frontier A = Classes.trace l.group (c i) ∧
      (P (frontier A)).toReal ≤ (P (frontier Ω)).toReal ∧
      (OrbitSurface.area l.group Ω).toReal - (P (frontier Ω)).toReal ≤
        (OrbitSurface.area l.group A).toReal := by
  let g := originalDomainCoherentLift Γ l Ω x
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le _ l.group (componentGroup_le l.group Ω x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le _ l.group (componentGroup_le l.group Ω x)
  have hGroupDiscrete : DiscreteTopology G :=
    DiscreteTopology.of_subset (inferInstance : DiscreteTopology Γ) (originalDomainPSLGroup_le Γ l Ω x)
  let : DiscreteTopology G := hGroupDiscrete
  let : IsCancelSMul G ℍ := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    intro a z ha
    let e := Subgroup.inclusion (originalDomainPSLGroup_le Γ l Ω x)
    apply (Subgroup.inclusion_injective (originalDomainPSLGroup_le Γ l Ω x))
    rw [map_one]
    exact IsCancelSMul.eq_one_of_smul (g := e a) (x := z) ha
  have hCoreArea : OrbitSurface.area H (imageDomain H C) ≠ ⊤ :=
    (StrongFGCore.Classical.finitelyGenerated_core_geometry G g hFG hNonElem).2.2.1
  obtain ⟨hYC,hRegular,hInterior⟩ :=
    actual_original_projected_axes_hull_regular Γ l Ω x hFG hNonElem
  have hMeasS : MeasurableSet (imageDomain H C) :=
    (imageDomain_closed H C (FGCore.core_invariant G g) (CoreCover.coreDomain_closed G)).measurableSet
  have hYArea : OrbitSurface.area l.group Y ≠ ⊤ := ne_top_of_le_ne_top hCoreArea
    (subgroup_quotient_area_image_le H l.group (componentGroup_le l.group Ω x)
      (imageDomain H C) hMeasS hYC.measurableSet)
  obtain ⟨i, p, hp, hpT, hAFinite, hContain, hF⟩ :=
    actual_embedded_hull_has_finite_outer_cap l.group hInfinite Y hRegular hInterior hYArea
      c hSimple hTraces hDisjoint hFiniteSide
  obtain ⟨f, hfInj, hfTrace, hfHomotopy⟩ := hOriginalLoops i
  let A := closure (connectedComponentIn (Classes.trace l.group (c i))ᶜ p)
  have hCapPerimeter : P (frontier A) ≤ P (frontier Ω) := by
    rw [hF, simple_primitive_waist_h1_eq_length l.group (c i) (hSimple i)]
    exact primitive_waist_length_le_original_frontier l.group Ω (c i) f hfInj hfTrace hfHomotopy
  have hOut := actual_original_axes_hull_exterior_area_le_frontier Γ l Ω x
    hΩ hx hNear hFinite hLocal hFG hNonElem
  have hCover : Ω ⊆ (Ω \ Y) ∪ A := by
    intro q hq
    by_cases h : q ∈ Y
    · exact Or.inr (hContain h)
    · exact Or.inl ⟨hq, h⟩
  have hVolume : OrbitSurface.area l.group Ω ≤ P (frontier Ω) + OrbitSurface.area l.group A :=
    (measure_mono hCover).trans ((measure_union_le _ _).trans (add_le_add_left hOut _))
  have hReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hPerimeter, hAFinite⟩) hVolume
  rw [ENNReal.toReal_add hPerimeter hAFinite] at hReal
  exact ⟨i, p, hp, hpT, hAFinite, hContain, hF, ENNReal.toReal_mono hPerimeter hCapPerimeter, by linarith⟩

local notation "VisibleWalls" => Subtype (fun c : Classes.Primitive l.group =>
  Set.Subset (Classes.trace l.group c) (OrbitSurface.projection l.group '' frontier C) ∧
  Set.Nonempty (Set.inter (frontier Y) (Classes.trace l.group c)))

/-- Matching disjoint physical frontier curves yields the deterministic
perimeter comparison independently of the existence of any finite side. -/
theorem actual_original_hull_perimeter_from_frontier_matching
    (F : Finset (Classes.Primitive l.group))
    (hVisible : frontier Y = ⋃ c ∈ F, Classes.trace l.group c)
    (f : ↥F → ClosedLoop (OrbitSurface l.group))
    (hf : ∀ c, (f c).Simple ∧ (f c).trace ⊆ frontier Ω ∧
      (primitiveLoop l.group (Classes.representative l.group c.val)).UnorientedFreelyHomotopic (f c))
    (hOldDisjoint : Pairwise fun c d => Disjoint (f c).trace (f d).trace) :
    P (frontier Y) ≤ P (frontier Ω) := by
  classical
  have hSimple (c : Classes.Primitive l.group) (hc : c ∈ F) : InjOn
      (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)) :=
    primitiveClass_simple_representative l.group c (f ⟨c,hc⟩)
      (hf ⟨c,hc⟩).1 (hf ⟨c,hc⟩).2.2
  let c : Fin F.card → Classes.Primitive l.group := fun i => (F.equivFin.symm i).val
  have hc (i : Fin F.card) : c i ∈ F := (F.equivFin.symm i).property
  have hTraces : frontier Y = ⋃ i, Classes.trace l.group (c i) := by
    rw [hVisible]
    ext p
    constructor
    · intro hp
      obtain ⟨d, hd, hpT⟩ := mem_iUnion₂.mp hp
      exact mem_iUnion.mpr ⟨F.equivFin ⟨d, hd⟩, by
        simpa only [c, Equiv.symm_apply_apply] using hpT⟩
    · intro hp
      obtain ⟨i, hpT⟩ := mem_iUnion.mp hp
      exact mem_iUnion₂.mpr ⟨c i, hc i, hpT⟩
  let old (i : Fin F.card) := f ⟨c i, hc i⟩
  have hcInj : Function.Injective c := fun _ _ h => F.equivFin.symm.injective (Subtype.ext h)
  have hOldPair : Pairwise fun i j => Disjoint (old i).trace (old j).trace := by
    intro i j hij
    exact hOldDisjoint (fun h => hij (hcInj (congrArg (fun w : ↥F => w.val) h)))
  have hOldMeas (i : Fin F.card) : MeasurableSet (old i).trace :=
    (isCompact_range (old i).map.continuous).measurableSet
  have hOldSub : (⋃ i, (old i).trace) ⊆ frontier Ω := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact (hf ⟨c i, hc i⟩).2.1 hi
  have hCharge (i : Fin F.card) : P (Classes.trace l.group (c i)) ≤ P (old i).trace := by
    rw [simple_primitive_waist_h1_eq_length l.group (c i) (hSimple (c i) (hc i))]
    exact (primitiveLoop_length_minimal l.group (Classes.representative l.group (c i))
      (old i) (hf ⟨c i, hc i⟩).2.2).trans
      (simple_closedLoop_length_le_trace_h1 (old i) (hf ⟨c i, hc i⟩).1)
  rw [hTraces]
  calc
    _ ≤ ∑ i, P (Classes.trace l.group (c i)) := measure_iUnion_fintype_le P _
    _ ≤ ∑ i, P (old i).trace := Finset.sum_le_sum fun i _ => hCharge i
    _ = P (⋃ i, (old i).trace) := by rw [measure_iUnion hOldPair hOldMeas, tsum_fintype]
    _ ≤ _ := measure_mono hOldSub

/-- An actual finite ambient frontier catalogue with matching disjoint
old boundary loops gives the original perimeter and outer-cap estimates. -/
theorem actual_original_hull_cap_bounds_from_frontier_matching_with_simple [PathConnectedSpace Ω]
    (hInfinite : OrbitSurface.area l.group univ = ⊤)
    (hΩ : IsOpen Ω) (hx : OrbitSurface.projection l.group x ∈ Ω)
    (hNear : ∀ q ∈ frontier Ω, ∀ V₀ ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V))
    (hFinite : OrbitSurface.area l.group Ω ≠ ⊤) (hPerimeter : P (frontier Ω) ≠ ⊤)
    (hLocal : ∀ K : Set ℍ, IsCompact K → (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier (OrbitSurface.projection l.group ⁻¹' Ω) ∩ K) < ⊤)
    (hFG : Subgroup.FG G) (hNonElem : ¬IsCyclic G)
    (F : Finset (Classes.Primitive l.group))
    (hVisible : frontier Y = ⋃ c ∈ F, Classes.trace l.group c)
    (hFiniteSide : ∀ c : ↥F,
      ∃ z ∉ Classes.trace l.group c.val,
        OrbitSurface.area l.group (connectedComponentIn (Classes.trace l.group c.val)ᶜ z) ≠ ⊤)
    (f : ↥F → ClosedLoop (OrbitSurface l.group))
    (hf : ∀ c, (f c).Simple ∧ (f c).trace ⊆ frontier Ω ∧
      (primitiveLoop l.group (Classes.representative l.group c.val)).UnorientedFreelyHomotopic (f c))
    (hOldDisjoint : Pairwise fun c d => Disjoint (f c).trace (f d).trace) :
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
  classical
  have hSimple (c : Classes.Primitive l.group) (hc : c ∈ F) : InjOn
      (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)) :=
    primitiveClass_simple_representative l.group c (f ⟨c,hc⟩)
      (hf ⟨c,hc⟩).1 (hf ⟨c,hc⟩).2.2
  have hDis (c : Classes.Primitive l.group) (hc : c ∈ F) (d : Classes.Primitive l.group)
      (hd : d ∈ F) (hne : c ≠ d) : Disjoint (Classes.trace l.group c) (Classes.trace l.group d) :=
    primitiveClass_traces_disjoint_of_ne l.group c d hne (f ⟨c,hc⟩) (f ⟨d,hd⟩)
      (hf ⟨c,hc⟩).1 (hf ⟨d,hd⟩).1 (hf ⟨c,hc⟩).2.2 (hf ⟨d,hd⟩).2.2
      (hOldDisjoint (fun h => hne (congrArg Subtype.val h)))
  let c : Fin F.card → Classes.Primitive l.group := fun i => (F.equivFin.symm i).val
  have hc (i : Fin F.card) : c i ∈ F := (F.equivFin.symm i).property
  have hTraces : frontier Y = ⋃ i, Classes.trace l.group (c i) := by
    rw [hVisible]
    ext p
    constructor
    · intro hp
      obtain ⟨d, hd, hpT⟩ := mem_iUnion₂.mp hp
      exact mem_iUnion.mpr ⟨F.equivFin ⟨d, hd⟩, by
        simpa only [c, Equiv.symm_apply_apply] using hpT⟩
    · intro hp
      obtain ⟨i, hpT⟩ := mem_iUnion.mp hp
      exact mem_iUnion₂.mpr ⟨c i, hc i, hpT⟩
  let old (i : Fin F.card) := f ⟨c i, hc i⟩
  have hcInj : Function.Injective c := fun _ _ h => F.equivFin.symm.injective (Subtype.ext h)
  have hOldPair : Pairwise fun i j => Disjoint (old i).trace (old j).trace := by
    intro i j hij
    exact hOldDisjoint (fun h => hij (hcInj (congrArg (fun w : ↥F => w.val) h)))
  have hPerim := actual_original_hull_perimeter_from_frontier_matching Γ l Ω x
    F hVisible f hf hOldDisjoint
  have hPair : Pairwise fun i j => Disjoint (Classes.trace l.group (c i))
      (Classes.trace l.group (c j)) := by
    intro i j hij
    apply hDis (c i) (hc i) (c j) (hc j)
    exact fun h => hij (hcInj h)
  obtain ⟨i, p, hp, hpT, hCap⟩ := actual_original_hull_cap_bounds Γ l Ω x hInfinite hΩ hx hNear
    hFinite hPerimeter hLocal hFG hNonElem c (fun i => hSimple (c i) (hc i)) hTraces hPair
    (fun i => hFiniteSide ⟨c i, hc i⟩)
    (fun i => ⟨old i, hf ⟨c i, hc i⟩⟩)
  exact ⟨hPerim, c i, hSimple (c i) (hc i), p, hp, hpT, hCap⟩

/-- Original cap bounds with the perimeter comparison. -/
theorem actual_original_hull_cap_bounds_from_frontier_matching [PathConnectedSpace Ω]
    (hInfinite : OrbitSurface.area l.group univ = ⊤)
    (hΩ : IsOpen Ω) (hx : OrbitSurface.projection l.group x ∈ Ω)
    (hNear : ∀ q ∈ frontier Ω, ∀ V₀ ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V))
    (hFinite : OrbitSurface.area l.group Ω ≠ ⊤) (hPerimeter : P (frontier Ω) ≠ ⊤)
    (hLocal : ∀ K : Set ℍ, IsCompact K → (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier (OrbitSurface.projection l.group ⁻¹' Ω) ∩ K) < ⊤)
    (hFG : Subgroup.FG G) (hNonElem : ¬IsCyclic G)
    (F : Finset (Classes.Primitive l.group))
    (hVisible : frontier Y = ⋃ c ∈ F, Classes.trace l.group c)
    (hFiniteSide : ∀ c : ↥F,
      ∃ z ∉ Classes.trace l.group c.val,
        OrbitSurface.area l.group (connectedComponentIn (Classes.trace l.group c.val)ᶜ z) ≠ ⊤)
    (f : ↥F → ClosedLoop (OrbitSurface l.group))
    (hf : ∀ c, (f c).Simple ∧ (f c).trace ⊆ frontier Ω ∧
      (primitiveLoop l.group (Classes.representative l.group c.val)).UnorientedFreelyHomotopic (f c))
    (hOldDisjoint : Pairwise fun c d => Disjoint (f c).trace (f d).trace) :
    P (frontier Y) ≤ P (frontier Ω) ∧
    ∃ c : Classes.Primitive l.group, ∃ p ∈ interior Y, p ∉ Classes.trace l.group c ∧
      let A := closure (connectedComponentIn (Classes.trace l.group c)ᶜ p)
      OrbitSurface.area l.group A ≠ ⊤ ∧ Y ⊆ A ∧ frontier A = Classes.trace l.group c ∧
      (P (frontier A)).toReal ≤ (P (frontier Ω)).toReal ∧
      (OrbitSurface.area l.group Ω).toReal - (P (frontier Ω)).toReal ≤
        (OrbitSurface.area l.group A).toReal := by
  obtain ⟨hP, c, _, hCap⟩ :=
    actual_original_hull_cap_bounds_from_frontier_matching_with_simple Γ l Ω x hInfinite
      hΩ hx hNear hFinite hPerimeter hLocal hFG hNonElem F hVisible hFiniteSide f hf hOldDisjoint
  exact ⟨hP, c, hCap⟩

/-- From the actual disjoint old boundary loops matching visible walls,
derive the exact embedded frontier, the full old-to-new perimeter comparison
and the outer-cap inequalities. Finite sides are used only for these walls. -/
theorem actual_original_hull_cap_bounds_from_visible_walls [PathConnectedSpace Ω]
    (hInfinite : OrbitSurface.area l.group univ = ⊤)
    (hΩ : IsOpen Ω) (hx : OrbitSurface.projection l.group x ∈ Ω)
    (hNear : ∀ q ∈ frontier Ω, ∀ V₀ ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V))
    (hFinite : OrbitSurface.area l.group Ω ≠ ⊤) (hPerimeter : P (frontier Ω) ≠ ⊤)
    (hLocal : ∀ K : Set ℍ, IsCompact K → (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier (OrbitSurface.projection l.group ⁻¹' Ω) ∩ K) < ⊤)
    (hFG : Subgroup.FG G) (hNonElem : ¬IsCyclic G)
    (hFiniteSide : ∀ c : VisibleWalls,
      ∃ z ∉ Classes.trace l.group c.val,
        OrbitSurface.area l.group (connectedComponentIn (Classes.trace l.group c.val)ᶜ z) ≠ ⊤)
    (hOriginalLoops : ∃ f : VisibleWalls → ClosedLoop (OrbitSurface l.group),
      (∀ c, (f c).Simple ∧ (f c).trace ⊆ frontier Ω ∧
        (primitiveLoop l.group (Classes.representative l.group c.val)).UnorientedFreelyHomotopic (f c)) ∧
      Pairwise fun c d => Disjoint (f c).trace (f d).trace) :
    P (frontier Y) ≤ P (frontier Ω) ∧
    ∃ c : Classes.Primitive l.group, ∃ p ∈ interior Y, p ∉ Classes.trace l.group c ∧
      let A := closure (connectedComponentIn (Classes.trace l.group c)ᶜ p)
      OrbitSurface.area l.group A ≠ ⊤ ∧ Y ⊆ A ∧ frontier A = Classes.trace l.group c ∧
      (P (frontier A)).toReal ≤ (P (frontier Ω)).toReal ∧
      (OrbitSurface.area l.group Ω).toReal - (P (frontier Ω)).toReal ≤
        (OrbitSurface.area l.group A).toReal := by
  classical
  obtain ⟨f, hf, hOldDisjoint⟩ := hOriginalLoops
  obtain ⟨F, hVisible, hWall, _, _⟩ :=
    actual_original_projected_axes_hull_frontier_multicurve Γ l Ω x hΩ hx hFG hNonElem
  have hMeet (c : Classes.Primitive l.group) (hc : c ∈ F) :
      (frontier Y ∩ Classes.trace l.group c).Nonempty := by
    let p := OrbitSurface.projection l.group ((Classes.representative l.group c).axis 0)
    have hp : p ∈ Classes.trace l.group c := ⟨_, mem_range_self 0, rfl⟩
    exact ⟨p, hVisible.symm ▸ mem_iUnion₂.mpr ⟨c, hc, hp⟩, hp⟩
  let wall (c : Classes.Primitive l.group) (hc : c ∈ F) : VisibleWalls :=
    ⟨c, hWall c hc, hMeet c hc⟩
  exact actual_original_hull_cap_bounds_from_frontier_matching Γ l Ω x hInfinite
    hΩ hx hNear hFinite hPerimeter hLocal hFG hNonElem F hVisible
    (fun c => hFiniteSide (wall c.val c.property))
    (fun c => f (wall c.val c.property))
    (fun c => hf (wall c.val c.property))
    (fun c d h => hOldDisjoint (fun he => h (Subtype.ext (congrArg (fun z : VisibleWalls => z.val) he))))

/-- Connect the physical (X.5) cap inequalities to ordinary smooth original
domains. Boundary length in the lift, finite quotient perimeter and
one-sided local slices are supplied by the actual smooth charts. -/
theorem actual_original_smooth_domain_hull_cap_bounds [PathConnectedSpace Ω]
    (hInfinite : OrbitSurface.area l.group univ = ⊤)
    (hΩ : IsOpen Ω) (hx : OrbitSurface.projection l.group x ∈ Ω)
    (hCompact : IsCompact (closure Ω)) (hSmooth : HasNativeSmoothBoundary l.group Ω)
    (hNonElem : ¬IsCyclic G)
    {k : ℕ} (c : Fin k → Classes.Primitive l.group)
    (hSimple : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (c i)).axis)
      (Ico 0 (Classes.length l.group (c i))))
    (hTraces : frontier Y = ⋃ i, Classes.trace l.group (c i))
    (hDisjoint : Pairwise fun i j => Disjoint (Classes.trace l.group (c i)) (Classes.trace l.group (c j)))
    (hFiniteSide : ∀ i, ∃ z ∉ Classes.trace l.group (c i),
      OrbitSurface.area l.group (connectedComponentIn (Classes.trace l.group (c i))ᶜ z) ≠ ⊤)
    (hOriginalLoops : ∀ i, ∃ f : ClosedLoop (OrbitSurface l.group),
      InjOn f.map (Ico (0 : unitInterval) 1) ∧ range f.map ⊆ frontier Ω ∧
      (primitiveLoop l.group (Classes.representative l.group (c i))).UnorientedFreelyHomotopic f) :
    ∃ i : Fin k, ∃ p ∈ interior Y, p ∉ Classes.trace l.group (c i) ∧
      let A := closure (connectedComponentIn (Classes.trace l.group (c i))ᶜ p)
      OrbitSurface.area l.group A ≠ ⊤ ∧ Y ⊆ A ∧ frontier A = Classes.trace l.group (c i) ∧
      (P (frontier A)).toReal ≤ (P (frontier Ω)).toReal ∧
      (OrbitSurface.area l.group Ω).toReal - (P (frontier Ω)).toReal ≤
        (OrbitSurface.area l.group A).toReal := by
  have hNear := actual_smooth_domain_preconnected_boundary_slices l.group Ω hSmooth
  have hFinite : OrbitSurface.area l.group Ω ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hCompact.measure_lt_top).ne
  have hPerimeter := (actual_precompact_smooth_domain_perimeter_finite l.group Ω hCompact hSmooth).ne
  have hLocal := actual_smooth_domain_upstairs_frontier_locally_finite l.group Ω hSmooth
  have hFG := originalDomainPSLGroup_fg Γ l Ω x hΩ hx hCompact hNear
  exact actual_original_hull_cap_bounds Γ l Ω x hInfinite hΩ hx hNear hFinite hPerimeter hLocal
    hFG hNonElem c hSimple hTraces hDisjoint hFiniteSide hOriginalLoops

/-- The same original (X.5) cap bounds apply to a transverse anchored union.
All physical boundary requirements follow on the unrounded original union. -/
theorem actual_original_transverse_union_hull_cap_bounds [PathConnectedSpace Ω]
    (D K : Set (OrbitSurface l.group)) (hUnion : Ω = D ∪ K)
    (hInfinite : OrbitSurface.area l.group univ = ⊤)
    (hD : IsOpen D) (hK : IsOpen K) (hx : OrbitSurface.projection l.group x ∈ Ω)
    (hDCompact : IsCompact (closure D)) (hKCompact : IsCompact (closure K))
    (hDSmooth : HasNativeSmoothBoundary l.group D) (hKSmooth : HasNativeSmoothBoundary l.group K)
    (hCross : NativeBoundariesTransverse l.group D K)
    (hNonElem : ¬IsCyclic G)
    {k : ℕ} (c : Fin k → Classes.Primitive l.group)
    (hSimple : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (c i)).axis)
      (Ico 0 (Classes.length l.group (c i))))
    (hTraces : frontier Y = ⋃ i, Classes.trace l.group (c i))
    (hDisjoint : Pairwise fun i j => Disjoint (Classes.trace l.group (c i)) (Classes.trace l.group (c j)))
    (hFiniteSide : ∀ i, ∃ z ∉ Classes.trace l.group (c i),
      OrbitSurface.area l.group (connectedComponentIn (Classes.trace l.group (c i))ᶜ z) ≠ ⊤)
    (hOriginalLoops : ∀ i, ∃ f : ClosedLoop (OrbitSurface l.group),
      InjOn f.map (Ico (0 : unitInterval) 1) ∧ range f.map ⊆ frontier Ω ∧
      (primitiveLoop l.group (Classes.representative l.group (c i))).UnorientedFreelyHomotopic f) :
    ∃ i : Fin k, ∃ p ∈ interior Y, p ∉ Classes.trace l.group (c i) ∧
      let A := closure (connectedComponentIn (Classes.trace l.group (c i))ᶜ p)
      OrbitSurface.area l.group A ≠ ⊤ ∧ Y ⊆ A ∧ frontier A = Classes.trace l.group (c i) ∧
      (P (frontier A)).toReal ≤ (P (frontier Ω)).toReal ∧
      (OrbitSurface.area l.group Ω).toReal - (P (frontier Ω)).toReal ≤
        (OrbitSurface.area l.group A).toReal := by
  subst Ω
  have hNear := actual_transverse_domain_union_preconnected_boundary_slices l.group D K
    hD hK hDSmooth hKSmooth hCross
  have hCompact : IsCompact (closure (D ∪ K)) := by
    rw [closure_union]
    exact hDCompact.union hKCompact
  have hFinite : OrbitSurface.area l.group (D ∪ K) ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hCompact.measure_lt_top).ne
  have hPerimeter := (actual_precompact_smooth_domain_union_perimeter_le l.group D K
    hDCompact hKCompact hDSmooth hKSmooth).1.ne
  have hLocal := actual_smooth_domain_union_upstairs_frontier_locally_finite l.group D K
    hDSmooth hKSmooth
  have hFG := originalDomainPSLGroup_fg Γ l (D ∪ K) x (hD.union hK) hx hCompact hNear
  exact actual_original_hull_cap_bounds Γ l (D ∪ K) x hInfinite (hD.union hK) hx hNear
    hFinite hPerimeter hLocal hFG hNonElem c hSimple hTraces hDisjoint hFiniteSide
    hOriginalLoops

end WP.V5.Local.ConformalWitness.AnchoredHull
