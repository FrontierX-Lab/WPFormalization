import Papers.WP.Proof.Geometry.ActualIdealLevelCoverage

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels

section PhysicalCatalogue
open ConvexDomain PrimitiveAxisBridge Axial FreeLoops
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C
local notation "K" => ConnectedComponents B
local notation "i" => boundaryComponentLift Δ F hs hd z hz
def physicalFrame (k : K) : SL(2, ℝ) :=
  liftFrame Δ (i k).val.1.val (i k).val.2

local notation "P" => physicalFrame Δ F hs hd z hz
local notation "T" => (fun k : K => boundaryLineTrace Γ C
  (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z) (P k))

/-- The original actual least period belonging to a genuine physical component. -/
def physicalPeriod (k : K) : ℝ := Classes.length Δ (i k).val.1.val

/-- An actual homeomorphism, chosen only from the proved original period/fiber theorem. -/
def physicalCircle (k : K) : AddCircle (physicalPeriod Δ F hs hd z hz k) ≃ₜ
    T k :=
  Classical.choose (cutLift_boundary_circle_homeomorph Δ F hs hd z hz
    (i k).val.1.val (i k).val.1.property (i k).val.2 (i k).property)

theorem physicalCircle_parameter (k : K) (t : ℝ) :
    (physicalCircle Δ F hs hd z hz k
      (t : AddCircle (physicalPeriod Δ F hs hd z hz k))).val.val.val =
    OrbitSurface.projection Γ (cutLiftAxis Δ (i k).val.1.val (i k).val.2 t) :=
  Classical.choose_spec (cutLift_boundary_circle_homeomorph Δ F hs hd z hz
    (i k).val.1.val (i k).val.1.property (i k).val.2 (i k).property) t

theorem physicalPeriod_pos (k : K) : 0 < physicalPeriod Δ F hs hd z hz k :=
  (Classes.representative Δ (i k).val.1.val).period_pos

/-- The chosen trace is EXACTLY its original component fiber, including every point. -/
theorem physicalTrace_component (k : K) :
    T k = {b : B | ConnectedComponents.mk b = k} := by
  have hP : range (conjugateAxis (P k)) ⊆ frontier C := by
    dsimp only [physicalFrame]
    rw [← axisLift_eq_normalized]
    exact (i k).property
  change boundaryLineTrace Γ C (pieceDomain_invariant Δ F z)
    (pieceDomain_closed Δ F z) (P k) = _
  rw [boundaryLineTrace_eq_component Γ C (pieceDomain_invariant Δ F z)
    (pieceDomain_closed Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
    (P k) hP (boundaryCutLiftPoint Δ F z (i k))
    (boundaryCutLiftPoint_mem_trace Δ F z (i k))]
  ext b
  rw [← ConnectedComponents.coe_eq_coe']
  change ConnectedComponents.mk b = boundaryCutLiftComponent Δ F z (i k) ↔ _
  rw [boundaryComponentLift_spec Δ F hs hd z hz k]
  rfl

/-- All actual components are clopen in B, without compactness of the whole Q. -/
theorem physicalTrace_clopen (k : K) : IsClopen (T k) := by
  apply boundaryLineTrace_isClopen Γ C (pieceDomain_invariant Δ F z)
    (pieceDomain_closed Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
  dsimp only [physicalFrame]
  rw [← axisLift_eq_normalized]
  exact (i k).property

/-- The genuine full finite circle family, not a list of separately existing circles. -/
def physicalCircleSumMap :
    (Σ k : K, AddCircle (physicalPeriod Δ F hs hd z hz k)) → B :=
  fun p => (physicalCircle Δ F hs hd z hz p.1 p.2).val

theorem physicalCircleSumMap_component
    (p : Σ k : K, AddCircle (physicalPeriod Δ F hs hd z hz k)) :
    ConnectedComponents.mk (physicalCircleSumMap Δ F hs hd z hz p) = p.1 := by
  have hp := (physicalCircle Δ F hs hd z hz p.1 p.2).property
  exact (Set.ext_iff.mp (physicalTrace_component Δ F hs hd z hz p.1) _).mp hp

theorem physicalCircleSumMap_bijective :
    Function.Bijective (physicalCircleSumMap Δ F hs hd z hz) := by
  constructor
  · rintro ⟨k, x⟩ ⟨l, y⟩ he
    have hk : k = l := by
      calc
        k = ConnectedComponents.mk (physicalCircleSumMap Δ F hs hd z hz ⟨k, x⟩) :=
          (physicalCircleSumMap_component Δ F hs hd z hz ⟨k, x⟩).symm
        _ = ConnectedComponents.mk (physicalCircleSumMap Δ F hs hd z hz ⟨l, y⟩) :=
          congrArg ConnectedComponents.mk he
        _ = l := physicalCircleSumMap_component Δ F hs hd z hz ⟨l, y⟩
    subst l
    have hxy : x = y := (physicalCircle Δ F hs hd z hz k).injective (Subtype.ext he)
    exact congrArg (Sigma.mk k) hxy
  · intro b
    let k : K := ConnectedComponents.mk b
    have hb : b ∈ T k := by rw [physicalTrace_component]; rfl
    exact ⟨⟨k, (physicalCircle Δ F hs hd z hz k).symm ⟨b, hb⟩⟩,
      congrArg Subtype.val ((physicalCircle Δ F hs hd z hz k).apply_symm_apply ⟨b, hb⟩)⟩

/-- The entire original physical boundary is homeomorphic to the finite sum of actual circles. -/
def physicalCircleSum :
    (Σ k : K, AddCircle (physicalPeriod Δ F hs hd z hz k)) ≃ₜ B := by
  refine (Equiv.ofBijective (physicalCircleSumMap Δ F hs hd z hz)
    (physicalCircleSumMap_bijective Δ F hs hd z hz)).toHomeomorphOfContinuousOpen ?_ ?_
  · apply continuous_sigma
    intro k
    exact continuous_subtype_val.comp (physicalCircle Δ F hs hd z hz k).continuous
  · apply isOpenMap_sigma.mpr
    intro k
    exact (physicalTrace_clopen Δ F hs hd z hz k).isOpen.isOpenMap_subtype_val.comp
      (physicalCircle Δ F hs hd z hz k).isOpenMap

theorem physicalCircleSum_forward :
    ⇑(physicalCircleSum Δ F hs hd z hz) =
      physicalCircleSumMap Δ F hs hd z hz := rfl

end PhysicalCatalogue

section CanonicalCircles
open ConvexDomain PrimitiveAxisBridge
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C
local notation "K" => ConnectedComponents B
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCusps.DepthTransport
open WP.Topology
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
local notation "Ke" => finiteCutCompactCore Δ F z hz
local notation "e" => finiteCutCoreDepth Δ F z hz
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "N" => ParabolicCuspClass Γ

/-- The actual physical point in the SAME original compact core. -/
def corePhysicalPoint (b : B) : Ke := ⟨b.val, by
  rw [← finiteCutDepthCore_original Δ F z hz hf hs hd]
  exact finiteCut_physical_mem_depthCore Δ F z hz hf hs hd e le_rfl b.val b.property⟩

theorem corePhysicalPoint_continuous : Continuous (corePhysicalPoint Δ F hs hd z hz hf) :=
  continuous_subtype_val.subtype_mk _

/-- The exact original signed e-horocycle, restricted to the SAME Ke. -/
def coreNeck (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    C(AddCircle (cuspClassShift (pieceGroup Δ F z) c), finiteCutCompactCore Δ F z hz) := by
  let f := finiteCutDepthHorocycle Δ F z hz hf hs hd (finiteCutCoreDepth Δ F z hz)
    (finiteCutCoreDepth_pos Δ F z hz) le_rfl c
  have hm (u : AddCircle (cuspClassShift (pieceGroup Δ F z) c)) :
      f u ∈ finiteCutCompactCore Δ F z hz := by
    rw [← finiteCutDepthCore_original Δ F z hz hf hs hd]
    exact finiteCutDepthHorocycle_mem Δ F z hz hf hs hd (finiteCutCoreDepth Δ F z hz)
      (finiteCutCoreDepth_pos Δ F z hz) le_rfl c u
  exact ⟨fun u => ⟨f u, hm u⟩, f.continuous.subtype_mk _⟩

def markedCoreBoundary : Set Ke := range (corePhysicalPoint Δ F hs hd z hz hf) ∪
  ⋃ c : N, range (coreNeck Δ F hs hd z hz hf c)

theorem coreNeck_frontier (c : N) (u : AddCircle (cuspClassShift Γ c)) :
    (coreNeck Δ F hs hd z hz hf c u).val.val ∈ frontier (cuspClassRegionAt Γ e c) := by
  rw [cuspClassRegionAt_representative,
    frontier_cuspRegion Γ (cuspClassPrimitive Γ c).val (cuspClassPrimitive Γ c).property
      (cuspClassFrame Γ c) (cuspClassShift Γ c) (cuspClassFrame_form Γ c)
      (cuspClassShift_ne_zero Γ c) e (finiteCutCoreDepth_pos Δ F z hz)
      (finiteCutCoreDepth_lt_quarter Δ F z hz)]
  exact ⟨u, rfl⟩

theorem coreNeck_injective (c : N) : Function.Injective (coreNeck Δ F hs hd z hz hf c) := by
  intro u v he
  apply (actualHorocycle_isClosedEmbedding Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) e
    (finiteCutCoreDepth_pos Δ F z hz) (finiteCutCoreDepth_lt_quarter Δ F z hz)).injective
  exact congrArg (fun p : Ke => p.val.val) he

theorem coreNecks_pairwise : Pairwise (fun c d : N => Disjoint
    (range (coreNeck Δ F hs hd z hz hf c)) (range (coreNeck Δ F hs hd z hz hf d))) := by
  intro c d hcd
  apply disjoint_left.mpr
  rintro p ⟨u, rfl⟩ ⟨v, hv⟩
  have hc := coreNeck_frontier Δ F hs hd z hz hf c u
  have hd := coreNeck_frontier Δ F hs hd z hz hf d v
  rw [congrArg (fun p : Ke => p.val.val) hv] at hd
  exact disjoint_left.mp (cuspClassBoundaries_pairwiseDisjoint Γ e
    (finiteCutCoreDepth_pos Δ F z hz) (finiteCutCoreDepth_lt_quarter Δ F z hz) hcd) hc hd

theorem corePhysical_neck_disjoint (c : N) :
    Disjoint (range (corePhysicalPoint Δ F hs hd z hz hf))
      (range (coreNeck Δ F hs hd z hz hf c)) := by
  apply disjoint_left.mpr
  rintro p ⟨b, rfl⟩ ⟨u, hu⟩
  have hp := coreNeck_frontier Δ F hs hd z hz hf c u
  have houter : (coreNeck Δ F hs hd z hz hf c u).val.val ∈
      closure (cuspClassRegionAt Γ (finiteCutDepthSupport Δ F z hz) c) :=
    (closure_mono (classRegion_mono Γ e (finiteCutDepthSupport Δ F z hz)
      (finiteCutDepthSupport_bounds Δ F z hz).2.1.le c)) (frontier_subset_closure hp)
  have hinside := finiteCut_depth_support_inside Δ F z hz c houter
  have hsub : componentOrbitImage Δ F z ⊆ interior (imageDomain Γ C) :=
    interior_maximal (image_mono subset_closure)
      ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ (cutComponent_open Δ F z))
  rw [congrArg (fun p : Ke => p.val.val) hu] at hinside
  exact disjoint_left.mp disjoint_interior_frontier (hsub hinside) b.property

def markedIndex := K ⊕ N

def markedPeriod : markedIndex Δ F z → ℝ :=
  Sum.elim (physicalPeriod Δ F hs hd z hz) (cuspClassShift Γ)

def markedCircleMap :
    (Σ i : markedIndex Δ F z, AddCircle (markedPeriod Δ F hs hd z hz i)) → Ke
  | ⟨.inl k, u⟩ => corePhysicalPoint Δ F hs hd z hz hf
      (physicalCircle Δ F hs hd z hz k u).val
  | ⟨.inr c, u⟩ => coreNeck Δ F hs hd z hz hf c u

theorem markedCircleMap_continuous : Continuous (markedCircleMap Δ F hs hd z hz hf) := by
  apply continuous_sigma
  intro i
  cases i with
  | inl k =>
      exact (corePhysicalPoint_continuous Δ F hs hd z hz hf).comp
        (continuous_subtype_val.comp (physicalCircle Δ F hs hd z hz k).continuous)
  | inr c => exact (coreNeck Δ F hs hd z hz hf c).continuous

theorem markedCircleMap_injective : Function.Injective
    (markedCircleMap Δ F hs hd z hz hf) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ he
  cases i with
  | inl k =>
    cases j with
    | inl l =>
      have hb : physicalCircleSumMap Δ F hs hd z hz ⟨k, u⟩ =
          physicalCircleSumMap Δ F hs hd z hz ⟨l, v⟩ :=
        Subtype.ext (congrArg (fun p : Ke => p.val) he)
      have h := (physicalCircleSumMap_bijective Δ F hs hd z hz).1 hb
      cases h
      rfl
    | inr c =>
      exact False.elim (disjoint_left.mp (corePhysical_neck_disjoint Δ F hs hd z hz hf c)
        ⟨(physicalCircle Δ F hs hd z hz k u).val, rfl⟩ ⟨v, he.symm⟩)
  | inr c =>
    cases j with
    | inl k =>
      exact False.elim (disjoint_left.mp (corePhysical_neck_disjoint Δ F hs hd z hz hf c)
        ⟨(physicalCircle Δ F hs hd z hz k v).val, he.symm⟩ ⟨u, rfl⟩)
    | inr d =>
      have hcd : c = d := by
        by_contra hn
        exact disjoint_left.mp (coreNecks_pairwise Δ F hs hd z hz hf hn)
          ⟨u, rfl⟩ ⟨v, he.symm⟩
      subst d
      have huv := coreNeck_injective Δ F hs hd z hz hf c he
      subst v
      rfl

theorem markedCircleMap_range : range (markedCircleMap Δ F hs hd z hz hf) =
    markedCoreBoundary Δ F hs hd z hz hf := by
  apply subset_antisymm
  · rintro p ⟨⟨i, u⟩, rfl⟩
    cases i with
    | inl k => exact Or.inl ⟨(physicalCircle Δ F hs hd z hz k u).val, rfl⟩
    | inr c => exact Or.inr (mem_iUnion.mpr ⟨c, u, rfl⟩)
  · rintro p (⟨b, rfl⟩ | hp)
    · obtain ⟨⟨k, u⟩, he⟩ := (physicalCircleSumMap_bijective Δ F hs hd z hz).2 b
      exact ⟨⟨.inl k, u⟩, congrArg (corePhysicalPoint Δ F hs hd z hz hf) he⟩
    · obtain ⟨c, u, rfl⟩ := mem_iUnion.mp hp
      exact ⟨⟨.inr c, u⟩, rfl⟩

/-- Every actual signed period is nonzero; no circular coordinate is replaced. -/
theorem markedPeriod_ne_zero (i : markedIndex Δ F z) :
    markedPeriod Δ F hs hd z hz i ≠ 0 := by
  cases i with
  | inl k => exact ne_of_gt (physicalPeriod_pos Δ F hs hd z hz k)
  | inr c => exact cuspClassShift_ne_zero Γ c

/-- The whole actual marked physical/cusp boundary is the genuine finite circle sum. -/
def markedCircleHomeomorph :
    (Σ i : markedIndex Δ F z, AddCircle (markedPeriod Δ F hs hd z hz i)) ≃ₜ
      markedCoreBoundary Δ F hs hd z hz hf := by
  classical
  let := finite_cut_boundary_components Δ F hs hd z hz
  let := finite_finiteCutCuspClasses Δ F z hz hf
  let : Finite (markedIndex Δ F z) := by
    change Finite (K ⊕ N)
    infer_instance
  let (i : markedIndex Δ F z) : CompactSpace (AddCircle (markedPeriod Δ F hs hd z hz i)) :=
    compactSpace_addCircle_of_ne_zero _ (markedPeriod_ne_zero Δ F hs hd z hz i)
  let f : (Σ i : markedIndex Δ F z, AddCircle (markedPeriod Δ F hs hd z hz i)) →
      markedCoreBoundary Δ F hs hd z hz hf := fun p =>
        ⟨markedCircleMap Δ F hs hd z hz hf p,
          (markedCircleMap_range Δ F hs hd z hz hf).subset (mem_range_self p)⟩
  have hi : Function.Injective f := fun _ _ he =>
    markedCircleMap_injective Δ F hs hd z hz hf (congrArg Subtype.val he)
  have hSurj : Function.Surjective f := by
    intro p
    obtain ⟨x, hx⟩ := (markedCircleMap_range Δ F hs hd z hz hf).symm.subset p.property
    exact ⟨x, Subtype.ext hx⟩
  have hc : Continuous f := (markedCircleMap_continuous Δ F hs hd z hz hf).subtype_mk _
  exact (Equiv.ofBijective f ⟨hi, hSurj⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap

theorem markedCircleHomeomorph_forward
    (p : Σ i : markedIndex Δ F z, AddCircle (markedPeriod Δ F hs hd z hz i)) :
    (markedCircleHomeomorph Δ F hs hd z hz hf p).val =
      markedCircleMap Δ F hs hd z hz hf p := rfl

end CanonicalCircles
end WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels

namespace WP.Topology.FiniteCircleComponents

def homeomorphComponents {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv := by
    intro p
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe p
    simp
  right_inv := by
    intro p
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe p
    simp

def sigmaComponents (I : Type) (X : I → Type) [∀ i, TopologicalSpace (X i)]
    [∀ i, ConnectedSpace (X i)] : ConnectedComponents (Σ i, X i) ≃ I :=
  ConnectedComponents.equivOfIsClopenOfIsConnected
    (fun _ => ⟨isClosed_range_sigmaMk, isOpen_range_sigmaMk⟩)
    (fun _i _j hij => disjoint_left.mpr fun _ ⟨_x, hx⟩ ⟨_y, hy⟩ =>
      hij (congrArg Sigma.fst (hx.trans hy.symm)))
    (eq_univ_of_forall fun ⟨i, x⟩ => mem_iUnion.mpr ⟨i, x, rfl⟩)
    (fun _ => isConnected_range continuous_sigmaMk)

theorem sigmaComponents_mk (I : Type) (X : I → Type) [∀ i, TopologicalSpace (X i)]
    [∀ i, ConnectedSpace (X i)] (i : I) (x : X i) :
    sigmaComponents I X (ConnectedComponents.mk ⟨i, x⟩) = i :=
  ConnectedComponents.equivOfIsClopenOfIsConnected_mk _ _ _ _ _ (mem_range_self x)

end WP.Topology.FiniteCircleComponents

namespace WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels
open ConvexDomain PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open WP.Topology.FiniteCircleComponents
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C

/-- Labels come from the genuine circle maps, including both empty families. -/
def markedBoundaryComponents :
    ConnectedComponents (markedCoreBoundary Δ F hs hd z hz hf) ≃
      ConnectedComponents B ⊕ ParabolicCuspClass Γ :=
  (homeomorphComponents (markedCircleHomeomorph Δ F hs hd z hz hf).symm).trans
    (sigmaComponents (markedIndex Δ F z) fun i => AddCircle (markedPeriod Δ F hs hd z hz i))

theorem markedBoundaryComponents_mk
    (i : markedIndex Δ F z) (u : AddCircle (markedPeriod Δ F hs hd z hz i)) :
    markedBoundaryComponents Δ F hs hd z hz hf
      (ConnectedComponents.mk (markedCircleHomeomorph Δ F hs hd z hz hf ⟨i, u⟩)) = i := by
  change sigmaComponents _ _ (ConnectedComponents.mk
    ((markedCircleHomeomorph Δ F hs hd z hz hf).symm
      (markedCircleHomeomorph Δ F hs hd z hz hf ⟨i, u⟩))) = i
  rw [Homeomorph.symm_apply_apply]
  exact sigmaComponents_mk _ (fun k => AddCircle (markedPeriod Δ F hs hd z hz k)) i u

theorem markedBoundaryComponents_card :
    Nat.card (ConnectedComponents (markedCoreBoundary Δ F hs hd z hz hf)) =
      Nat.card (ConnectedComponents B) + Nat.card (ParabolicCuspClass Γ) := by
  let := finite_cut_boundary_components Δ F hs hd z hz
  let := finite_finiteCutCuspClasses Δ F z hz hf
  exact (Nat.card_congr (markedBoundaryComponents Δ F hs hd z hz hf)).trans
    Nat.card_sum

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.EuclideanConvexFan

/-- A reusable bridge on the caller's actual q0/arc tuple; the normal producer below supplies it. -/
theorem freeArcImage_eq_markedCoreBoundary {ι κ : Type} (physical : ι → Prop)
    (side : ι → Set ℍ) (level : κ → Set ℍ) (δ : ℝ) (hδ : 0 < δ)
    (hδe : δ ≤ finiteCutCoreDepth Δ F z hz) (hδsmall : δ < 1 / 4)
    (arc : ι ⊕ κ → unitInterval → ℍ)
    (hm : ∀ a t, arc a t ∈ relativeFiniteCutTruncatedDomain Δ F z hz hf δ)
    (hsideRange : ∀ i, range (arc (.inl i)) =
      side i ∩ relativeFiniteCutTruncatedDomain Δ F z hz hf δ)
    (hside : ∀ i, physical i → side i ⊆ frontier C ∩ relativeFiniteCutDomain Δ F z hz hf)
    (hcover : ∀ p : Space Γ C, p ∈ boundary Γ C ↔
      ∃ i, physical i ∧ ∃ x ∈ side i, OrbitSurface.projection Γ x = p.val)
    (hlevelRange : ∀ i, range (arc (.inr i)) = level i)
    (hlevels : (⋃ i, OrbitSurface.projection Γ '' level i) =
      ⋃ c : ParabolicCuspClass Γ, frontier (cuspClassRegionAt Γ δ c)) :
    freeArcImage physical (WP.Topology.FiniteActualArcs.projectArc
      (relativeFiniteCutTruncatedDomain Δ F z hz hf δ) arc hm
        (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe)) =
      markedCoreBoundary Δ F hs hd z hz hf := by
  have hP := physical_arc_ranges Δ F z hz hf hs hd δ hδ hδe physical side
    (fun i => arc (.inl i)) (fun i t => hm (.inl i) t) hsideRange hside hcover
  have hN := ideal_arc_ranges Δ F z hz hf hs hd δ hδ hδe hδsmall level
    (fun i => arc (.inr i)) (fun i t => hm (.inr i) t) hlevelRange hlevels
  change (⋃ i, ⋃ (_hi : physical i), range (fun t =>
      relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe
        ⟨arc (.inl i) t, hm (.inl i) t⟩)) ∪
    (⋃ i, range (fun t => relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe
      ⟨arc (.inr i) t, hm (.inr i) t⟩)) = _
  rw [hP, hN]
  ext p
  constructor
  · rintro (hp | ⟨c, u, hu⟩)
    · exact Or.inl ⟨⟨p.val, hp⟩, Subtype.ext rfl⟩
    · exact Or.inr (mem_iUnion.mpr ⟨c, u, Subtype.ext hu.symm⟩)
  · rintro (⟨b, rfl⟩ | hp)
    · exact Or.inl b.property
    · obtain ⟨c, u, rfl⟩ := mem_iUnion.mp hp
      exact Or.inr ⟨c, u, rfl⟩

local notation "o" => finiteCutInteriorCoreCenter Δ F z hz hf
local notation "T" => relativePhysicalSupportLines Δ F z hz hf hs hd
local notation "D" => relativeFiniteCutDomain Δ F z hz hf

/-- Original normal data supply the SAME literal free-arc boundary,
whole circles and actual labels. -/
theorem exists_actual_relative_free_boundary_labels (σ : ℝ) (hσ : 0 < σ) :
    ∃ G : Finset Γ, ∃ ℓ : (G ⊕ T) → ℂ →ᴬ[ℝ] ℝ,
    ∃ hc : klein o ∈ interior (affineRegion ℓ),
    ∃ hsub : affineRegion ℓ ⊆ closedBall (0 : ℂ) 1,
    ∃ label : Fin (affineVertices ℓ).card → G ⊕ T,
    ∃ P : MixedIdealIndex ℓ (klein o) hc → SL(2, ℝ),
    ∃ q : MixedIdealIndex ℓ (klein o) hc → ℝ,
    ∃ δ : ℝ, ∃ hq : ∀ i, q i ≠ 0, ∃ hδ : 0 < δ,
    ∃ hδe : δ ≤ finiteCutCoreDepth Δ F z hz,
      (δ < σ ∧ δ < finiteCutCoreDepth Δ F z hz ∧ δ < 1 / 8) ∧
    ∃ hm : ∀ a : MixedBoundaryPiece ℓ (klein o) hc, ∀ t : unitInterval,
      mixedBoundaryArc ℓ (klein o) hc P q δ hq hδ hsub a t ∈
        relativeFiniteCutTruncatedDomain Δ F z hz hf δ,
      let A := relativeFiniteCutTruncatedDomain Δ F z hz hf δ
      let arc := mixedBoundaryArc ℓ (klein o) hc P q δ hq hδ hsub
      let q0 := relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe
      let Q0 := WP.Topology.FiniteActualArcs.projectArc A arc hm q0
      let Bfree := freeArcImage (fun i => ∃ t : T, label i = .inr t) Q0
      Bfree = markedCoreBoundary Δ F hs hd z hz hf ∧
      ∃ H : (Σ i : markedIndex Δ F z, AddCircle (markedPeriod Δ F hs hd z hz i)) ≃ₜ Bfree,
        (∀ p, (H p).val = markedCircleMap Δ F hs hd z hz hf p) ∧
        ∃ L : ConnectedComponents Bfree ≃ ConnectedComponents B ⊕ ParabolicCuspClass Γ,
          (∀ i u, L (ConnectedComponents.mk (H ⟨i, u⟩)) = i) ∧
          Nat.card (ConnectedComponents Bfree) =
            Nat.card (ConnectedComponents B) + Nat.card (ParabolicCuspClass Γ) := by
  classical
  let := finite_cut_boundary_components Δ F hs hd z hz
  let := finite_finiteCutCuspClasses Δ F z hz hf
  obtain ⟨G, hG, ℓ, hc, hclosure, hseam, hphysical, _hn, _hcycle,
    label, _hlabelInj, hlabel, hpoint, hsub, hcompact, _H, _hH, _htriangle, hfinite, _hpair,
    γ, P, q, _Y, hframe, _hY, δ, _hδp, hδσ, hδe, hδsmall, _hhigh, _hstrip, _havoid,
    _hdisj, hcut, _hcore, hside, _hboundary, _hKfront, _hPfront, _hJordan, _hfill,
    _p, _hpF, _hpI, _hpchar, _hFiniteLabels, _hMateRaw, _hA, _hpF0, _a0, _hτ, _b,
    _p', _hp'def, _hp'Sp, _hp'F, _hp'I, _hp'Seg, _hp'glue,
    _hm, _hInvMate, _hNoFixed, _hNorm, _hPhys, _hHoro, hq, hδ, hArcA, _hZero, _hCW, harcs⟩ :=
      exists_actual_relative_cellular_euler Δ F z hz hf hs hd σ hσ
  let phys := fun i => ∃ t : T, label i = .inr t
  let side := fun i => {x : ℍ | klein x ∈ segment ℝ (orderedAffineVertex ℓ (klein o) hc i)
    (orderedAffineVertex ℓ (klein o) hc (finRotate (affineVertices ℓ).card i))}
  let level := fun i => D ∩ {x : ℍ | ((P i)⁻¹ • x).im = actualHorocycleHeight (q i) δ}
  let arc := mixedBoundaryArc ℓ (klein o) hc P q δ hq hδ hsub
  have hsideF (i) (hi : phys i) : side i ⊆ frontier C ∩ D := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := (hfinite i hi).1 hx
    exact (klein_injective hyx) ▸ hy
  have hclass := actual_topology_family_open_physical_classification Δ F z hz hf hs hd
    G hG ℓ hc hclosure hpoint hcompact hseam hphysical label hlabel
  have hmarked := realMarkedSideImage_eq_boundary Γ C o ℓ hc phys
    (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z) hclosure hpoint hsub hcompact
    (pieceDomain_geodesicallyConvex Δ F z)
    (component_subset_interior_domain Δ F z
      (finiteCutInteriorCoreCenter_mem_component Δ F z hz hf))
    (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
    (fun i x hx => (hclass i x hx).2)
  have hcover (p : Space Γ C) : p ∈ boundary Γ C ↔
      ∃ i, phys i ∧ ∃ x ∈ side i, OrbitSurface.projection Γ x = p.val := by
    rw [← hmarked]
    constructor
    · rintro ⟨i, hi, x, hx, hp⟩
      exact ⟨i, hi, x.val, hx, congrArg Subtype.val hp.symm⟩
    · rintro ⟨i, hi, x, hx, hp⟩
      exact ⟨i, hi, ⟨x, (hsideF i hi hx).2⟩, hx, Subtype.ext hp.symm⟩
  have hsideRange (i) : range (arc (.inl i)) =
      side i ∩ relativeFiniteCutTruncatedDomain Δ F z hz hf δ :=
    ((hside hq hδ).1 i).2.2.2.2.1
  have hlevelRange (i) : range (arc (.inr i)) = level i := (harcs i (hq i) hδ).2.1
  have hlevels := projected_ideal_levels_eq_canonical_frontiers Δ F z hz hf hs hd γ P q
    (fun i => (hframe i).2.1) hq (fun i => (hframe i).2.2.2.1) δ hδ hδe.le
    (hδsmall.trans (by norm_num)) hcut
  have heq := freeArcImage_eq_markedCoreBoundary Δ F hs hd z hz hf phys side level δ hδ
    hδe.le (hδsmall.trans (by norm_num)) arc hArcA hsideRange hsideF hcover hlevelRange hlevels
  refine ⟨G, ℓ, hc, hsub, label, P, q, δ, hq, hδ, hδe.le,
    ⟨hδσ, hδe, hδsmall⟩, hArcA, heq, ?_⟩
  let H := (markedCircleHomeomorph Δ F hs hd z hz hf).trans (Homeomorph.setCongr heq.symm)
  let L := (homeomorphComponents (Homeomorph.setCongr heq)).trans
    (markedBoundaryComponents Δ F hs hd z hz hf)
  refine ⟨H, fun _ => rfl, L, ?_, ?_⟩
  · intro i u
    change markedBoundaryComponents Δ F hs hd z hz hf
      (ConnectedComponents.mk (markedCircleHomeomorph Δ F hs hd z hz hf ⟨i, u⟩)) = i
    exact markedBoundaryComponents_mk Δ F hs hd z hz hf i u
  · exact (Nat.card_congr L).trans Nat.card_sum

end WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels


