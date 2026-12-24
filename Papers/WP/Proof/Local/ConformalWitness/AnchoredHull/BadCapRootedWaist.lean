import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeBadCapAnchor
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FilledNativePlanarTopology
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.BoundaryStraightening
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.NativePointArea
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalWaistSides
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FixedSurfaceCatalogue
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Finite
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.GoodPantsClassCount

/-! Every original bad cap containing a physical root in its interior
has an actual unoriented waist at that same root. Distinct capped subsets
cannot select the same unoriented waist class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordGraphBorel
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.Topology.StandardOrientable WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Stage1 WP.V5.Stage1.CylinderArea WP.V5.Stage1.LiteralCutTransplant
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
local notation "SLarea" => WP.Geometry.HyperbolicModel.OrbitSurface.area l.group

private theorem native_cap_transport_area (C : Set (WP.Geometry.HyperbolicModel.OrbitSurface l.group)) :
    area Γ (liftHomeomorph Γ l '' C) = SLarea C := by
  let e := liftHomeomorph Γ l
  have hMP := WP.V5.Local.ConformalWitness.CuspDiskFamily.actual_lift_area_preserving Γ l
  have hEmb : MeasurableEmbedding (liftForward Γ l) := e.toMeasurableEquiv.measurableEmbedding
  change area Γ (liftForward Γ l '' C) = SLarea C
  rw [← hMP.map_eq, hEmb.map_apply, (liftForward_bijective Γ l).injective.preimage_image]

/-- A physical rooted bad cap, specified by its closed set, recovers the
open side of an actual primitive waist, with its exact badness parameters. -/
theorem actual_native_bad_cap_interior_has_waist
    (h : ℝ) (K : Set (OrbitSurface Γ)) (hK : K ∈ nativePSLBadGeodesicCaps Γ l h)
    (x : ℍ) (hInterior : projection Γ x ∈ interior K) :
    ∃ a : NativeAxialPrimitive Γ,
      hasSimpleWaistTrace Γ a.val ∧ x ∉ translatedAxis Γ a.val ∧
      K = closure (waistOpenSide Γ a.val x) ∧
      waistOpenSideArea Γ a.val x = area Γ K ∧ waistOpenSideArea Γ a.val x ≠ ⊤ ∧
      pslWaistLength a.val ≤ h * (waistOpenSideArea Γ a.val x).toReal := by
  obtain ⟨C,⟨hFinite,hBad,c,hSimple,z,hz,hC,hFront⟩,rfl⟩ := hK
  let e := liftHomeomorph Γ l
  have hI : π x ∈ interior C := by
    change e (π x) ∈ interior (e '' C) at hInterior
    rwa [← e.image_interior, e.injective.mem_set_image] at hInterior
  have hx : π x ∉ Classes.trace l.group c := fun hT => (hFront.symm ▸ hT).2 hI
  have hxC : π x ∈ C := interior_subset hI
  rw [hC] at hxC
  have hxOpen := closure_connectedComponentIn_inter_subset (Classes.trace l.group c)ᶜ z
    (show π x ∈ closure (connectedComponentIn (Classes.trace l.group c)ᶜ z) ∩
      (Classes.trace l.group c)ᶜ from ⟨hxC,hx⟩)
  rw [connectedComponentIn_eq hxOpen] at hC
  obtain ⟨a,ha⟩ := nativeAxialClass_surjective Γ l c
  have hTrace : Classes.trace l.group c = π '' axisSet a.val :=
    ha ▸ nativeAxialClass_trace Γ l a
  have hS : hasSimpleWaistTrace Γ a.val :=
    (nativeAxialClass_simple_iff Γ l a).mpr (ha.symm ▸ hSimple)
  have hx' : x ∉ translatedAxis Γ a.val :=
    (projection_avoids_original_trace_iff Γ l a.val c hTrace x).mp hx
  have hImg : e '' connectedComponentIn (Classes.trace l.group c)ᶜ (π x) =
      waistOpenSide Γ a.val x := by
    have hT : e '' Classes.trace l.group c = projection Γ '' axisSet a.val := by
      rw [hTrace, image_image]
      rfl
    have hr := e.image_connectedComponentIn (show π x ∈ (Classes.trace l.group c)ᶜ from hx)
    rw [e.image_compl,hT] at hr
    exact hr
  have hClose : (e '' C) = closure (waistOpenSide Γ a.val x) := by
    rw [hC,e.image_closure,hImg]
  have hOpenArea : waistOpenSideArea Γ a.val x = SLarea C := by
    rw [waistOpenSideArea_eq_area Γ l _ a.property.1.1 a.property.2,
      original_waist_open_side_area Γ l a.val c hTrace x hx,hC,
      actual_waist_component_closure_area_eq Γ l c (π x) hx]
  have hClosedArea : area Γ (e '' C) = SLarea C := native_cap_transport_area Γ l C
  have hLength : Classes.length l.group c = pslWaistLength a.val :=
    ha ▸ nativeAxialClass_length Γ l a
  have hLenNonneg := (Classes.length_pos l.group c).le
  rw [hFront, simple_primitive_waist_h1_eq_length l.group c hSimple,
    ENNReal.toReal_ofReal hLenNonneg, hLength] at hBad
  exact ⟨a,hS,hx',hClose,hOpenArea.trans hClosedArea.symm,
    hOpenArea.symm ▸ hFinite, hOpenArea.symm ▸ hBad⟩

include l in
omit [DiscreteTopology l.group] in
/-- At the same physical root, an unoriented waist class determines a
single closed cap. This proves the relevant direction of deduplication
for arbitrary families of actual caps with their physically matched waists. -/
theorem pairwise_cuspConjugate_not_of_distinct_rooted_caps
    {ι : Type*} (K : ι → Set (OrbitSurface Γ)) (hK : Function.Injective K)
    (a : ι → NativeAxialPrimitive Γ) (x : ℍ)
    (hClose : ∀ i, K i = closure (waistOpenSide Γ (a i).val x)) :
    Pairwise fun i j => ¬ cuspConjugate Γ (a i).val (a j).val := by
  intro i j hij hConj
  apply hij
  apply hK
  let e := liftHomeomorph Γ l
  have hClass := (nativeAxialClass_eq_iff Γ l (a i) (a j)).mpr hConj
  have hTrace : projection Γ '' axisSet (a i).val = projection Γ '' axisSet (a j).val := by
    have h (b : NativeAxialPrimitive Γ) :
        e '' Classes.trace l.group (nativeAxialClass Γ l b) = projection Γ '' axisSet b.val := by
      rw [nativeAxialClass_trace, image_image]
      rfl
    rw [← h (a i), ← h (a j), hClass]
  rw [hClose,hClose,waistOpenSide,waistOpenSide,hTrace]

/-- The original entire planar surface assigns each physical bad cap
one of the fixed area values in the (X.3) sum. -/
theorem actual_native_bad_cap_has_fixed_physical_area
    (h : ℝ) (hInfinite : area Γ univ = ⊤)
    (hPlan : ∀ (Z : Set (OrbitSurface Γ)), IsCompact Z → ∀ (D : Set Z) (g m : ℕ),
      Nonempty (PairModel Z D g m) → g = 0)
    (K : Set (OrbitSurface Γ)) (hK : K ∈ nativePSLBadGeodesicCaps Γ l h) :
    ∃ j, area Γ K = ENNReal.ofReal (localFiniteCapArea j) := by
  obtain ⟨C,⟨hFinite,_,c,hSimple,z,hz,hC,_⟩,rfl⟩ := hK
  obtain ⟨x,rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group z
  let V := connectedComponentIn (Classes.trace l.group c)ᶜ (π x)
  have hCV : SLarea C = SLarea V := by
    rw [hC]
    exact actual_waist_component_closure_area_eq Γ l c (π x) hz
  have hAll := (WP.V5.Local.ConformalWitness.CuspDiskFamily.actual_lift_total_area Γ l).trans hInfinite
  obtain ⟨hArea,hCount⟩ := actual_finite_planar_waist_cap_area_and_cusp_count l.group c x hz
    hSimple hAll (hCV ▸ hFinite) (coherent_lift_compact_pairs_planar Γ l hPlan)
  let n := Nat.card (ParabolicCuspClass (pieceGroup l.group {c} x))
  refine ⟨n-2,?_⟩
  change 2 ≤ n at hCount
  rw [native_cap_transport_area Γ l C, ← ENNReal.ofReal_toReal hFinite, hCV]
  rw [show (SLarea V).toReal = 2 * Real.pi * ((n : ℝ) - 1) from hArea]
  congr 1
  unfold localFiniteCapArea
  rw [Nat.cast_sub hCount]
  push_cast
  ring

/-- The closure of a finite, rooted separating side satisfies the
actual closed-cap definition with the same geometric area and waist. -/
theorem actual_waist_side_yields_rooted_bad_cap
    (a : NativeAxialPrimitive Γ) (hSimple : hasSimpleWaistTrace Γ a.val)
    (x : ℍ) (hx : x ∉ translatedAxis Γ a.val)
    (hSep : let p : WaistSideRoot := ⟨((Γ,a.val),x),a.property.1.1,a.property.2,hx⟩
      waistSeparates p)
    (h : ℝ) (hFinite : waistOpenSideArea Γ a.val x ≠ ⊤)
    (hBad : pslWaistLength a.val ≤ h * (waistOpenSideArea Γ a.val x).toReal) :
    let K := closure (waistOpenSide Γ a.val x)
    K ∈ nativePSLBadGeodesicCaps Γ l h ∧ projection Γ x ∈ interior K ∧
      area Γ K = waistOpenSideArea Γ a.val x ∧ frontier K = projection Γ '' axisSet a.val := by
  let e := liftHomeomorph Γ l
  let c := nativeAxialClass Γ l a
  let T := Classes.trace l.group c
  let U := connectedComponentIn Tᶜ (π x)
  let p : WaistSideRoot := ⟨((Γ,a.val),x),a.property.1.1,a.property.2,hx⟩
  have hTrace : T = π '' axisSet a.val := nativeAxialClass_trace Γ l a
  have hT : e '' T = projection Γ '' axisSet a.val := by
    rw [hTrace,image_image]
    rfl
  have hxT : π x ∉ T := (projection_avoids_original_trace_iff Γ l a.val c hTrace x).mpr hx
  have hImage (y : WP.Geometry.HyperbolicModel.OrbitSurface l.group) (hy : y ∉ T) :
      e '' connectedComponentIn Tᶜ y = connectedComponentIn (projection Γ '' axisSet a.val)ᶜ (e y) := by
    rw [e.image_connectedComponentIn hy,e.image_compl,hT]
  have hUi : e '' U = waistOpenSide Γ a.val x := hImage (π x) hxT
  obtain ⟨q,hq,hDiff⟩ := (waistSeparates_iff_actual_other_component p l).mp hSep
  obtain ⟨y,rfl⟩ := e.surjective q
  have hy : y ∉ T := fun h => hq (hT ▸ mem_image_of_mem e h)
  let V := connectedComponentIn Tᶜ y
  have hUV : U ≠ V := fun he => hDiff (hUi.symm.trans ((congrArg (fun D => e '' D) he).trans (hImage y hy)))
  have hSimpleC := (nativeAxialClass_simple_iff Γ l a).mp hSimple
  obtain ⟨_,⟨hFU,_⟩,⟨hFV,_⟩⟩ :=
    actual_separating_waist_sides l.group c hSimpleC (π x) y hxT hy hUV
  change frontier U = T at hFU
  change frontier V = T at hFV
  have hIU : interior U = U := by
    apply interior_subset.antisymm
    intro z hz
    by_contra hNo
    exact (connectedComponentIn_subset Tᶜ (π x) hz) (hFU ▸ ⟨subset_closure hz,hNo⟩)
  have hCl : closure U = U ∪ T := by rw [← hFU, ← closure_eq_self_union_frontier]
  have hV (z) (hz : z ∈ V) : z ∉ closure U := by
    rw [hCl]
    rintro (hu | ht)
    · exact hUV ((connectedComponentIn_eq hu).trans (connectedComponentIn_eq hz).symm)
    · exact (connectedComponentIn_subset Tᶜ y hz) ht
  have hInt : interior (closure U) = U := by
    have hMono : interior U ⊆ interior (closure U) := interior_mono subset_closure
    rw [hIU] at hMono
    apply Subset.antisymm _ hMono
    intro z hz
    rcases hCl ▸ interior_subset hz with hzU | hzT
    · exact hzU
    · have hzCl : z ∈ closure V := (hFV.symm ▸ hzT).1
      obtain ⟨w,hwI,hwV⟩ := mem_closure_iff.mp hzCl (interior (closure U))
        isOpen_interior hz
      exact (hV w hwV (interior_subset hwI)).elim
  have hFront : frontier (closure U) = T := by
    change closure (closure U) \ interior (closure U) = T
    rw [closure_closure,hInt]
    simpa only [frontier,hIU] using hFU
  have hK : e '' closure U = closure (waistOpenSide Γ a.val x) := by rw [e.image_closure,hUi]
  have hOpenArea : SLarea (closure U) = waistOpenSideArea Γ a.val x := by
    rw [waistOpenSideArea_eq_area Γ l _ a.property.1.1 a.property.2,
      original_waist_open_side_area Γ l a.val c hTrace x hxT,
      actual_waist_component_closure_area_eq Γ l c (π x) hxT]
  have hPeriod : Classes.length l.group c = pslWaistLength a.val :=
    nativeAxialClass_length Γ l a
  have hPeriodNonneg := (Classes.length_pos l.group c).le
  have hBadSL : (Measure.hausdorffMeasure 1 (frontier (closure U))).toReal ≤
      h * (SLarea (closure U)).toReal := by
    rw [hFront, simple_primitive_waist_h1_eq_length l.group c hSimpleC,
      ENNReal.toReal_ofReal hPeriodNonneg, hOpenArea, hPeriod]
    exact hBad
  change closure (waistOpenSide Γ a.val x) ∈ nativePSLBadGeodesicCaps Γ l h ∧ _
  rw [← hK]
  refine ⟨⟨closure U,⟨hOpenArea.symm ▸ hFinite,hBadSL,c,hSimpleC,π x,hxT,rfl,hFront⟩,rfl⟩,
    ?_,(native_cap_transport_area Γ l _).trans hOpenArea,?_⟩
  · change e (π x) ∈ interior (e '' closure U)
    rw [← e.image_interior, hInt]
    exact mem_image_of_mem e (mem_connectedComponentIn hxT)
  · rw [← e.image_frontier,hFront,hT]

include l in
/-- Distinct actual waist classes of rooted bad caps give distinct closed
subsets. Equality of subsets implies equality of the original waist traces. -/
theorem rooted_bad_cap_assignment_injective
    {ι : Type*} (a : ι → NativeAxialPrimitive Γ) (K : ι → Set (OrbitSurface Γ))
    (hDistinct : Pairwise fun i j => ¬ cuspConjugate Γ (a i).val (a j).val)
    (hFrontier : ∀ i, frontier (K i) = projection Γ '' axisSet (a i).val) :
    Function.Injective K := by
  intro i j he
  by_contra hNe
  apply hDistinct hNe
  apply (nativeAxialClass_eq_iff Γ l (a i) (a j)).mp
  apply WP.V5.Stage1.FinitePrimitive.primitive_trace_injective l.group
  let e := liftHomeomorph Γ l
  apply e.injective.image_injective
  have h (b : NativeAxialPrimitive Γ) :
      e '' Classes.trace l.group (nativeAxialClass Γ l b) = projection Γ '' axisSet b.val := by
    rw [nativeAxialClass_trace,image_image]
    rfl
  rw [h,h,← hFrontier i,← hFrontier j,he]

end WP.V5.Local.ConformalWitness.AnchoredHull
