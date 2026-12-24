import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPartialCutAuxiliaryReference
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPartialCutCurvePathAssembly
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSameShoreSurgery
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOppositeShoreSurgery
import Papers.WP.Proof.Local.BorderedSource.FiniteCutRootGenus
import Papers.WP.Proof.Local.BorderedSource.FiniteAreaCutModel
import Papers.WP.Proof.Geometry.ActualActiveAuxiliaryCuffSide
import Papers.WP.Proof.Geometry.ActualCrossingArcOnIncidentSide
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualConsecutiveSignedReturn

/-! The higher-intersection reduction selects an actual active cut side
and uses the original same-shore or opposite-shore geometry there. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.MarkedReference WP.V5.Local.CoreEndsDictionary
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open FiniteCut.GlobalFactory ConvexDomain RegionCompletion
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Stage1.FinitePrimitive

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Δ" => l.group
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
local notation "π₀" => projection R.val
local notation "e" => WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph R.val l
local notation "m" => pantsDimension g n

private theorem original_partial_cut_count_comm (a b : ActualSimpleOriginalCurve R.val) :
    actualCurveTraceIntersectionCount a b = actualCurveTraceIntersectionCount b a := by
  classical
  by_cases he : curveTrace a.val = curveTrace b.val
  · simp [actualCurveTraceIntersectionCount,he]
  · simp only [actualCurveTraceIntersectionCount,he,Ne.symm he,ite_false]
    rw [inter_comm]

include l

set_option maxHeartbeats 2600000 in
-- The original finite labels, active side and both signed geometric cases use the same quotient.
/-- Above one intersection there is a genuine original intermediate curve
with both intersection numbers strictly smaller, preserving the partial cut. -/
theorem actual_partial_cut_higher_intersection_surgery
    (A : Finset (Set (OrbitSurface R.val))) (D : ReferencePants R P g)
    (hD : A ⊆ originalPantsCurveTraces D) (hRank : A.card + 2 ≤ m)
    (a b : ActualSimpleCurveApartFrom A)
    (hTwo : 2 ≤ actualCurveTraceIntersectionCount a.val b.val) :
    ∃ w : ActualSimpleCurveApartFrom A,
      actualCurveTraceIntersectionCount a.val w.val <
        actualCurveTraceIntersectionCount a.val b.val ∧
      actualCurveTraceIntersectionCount w.val b.val <
        actualCurveTraceIntersectionCount a.val b.val := by
  classical
  have hNe : curveTrace a.val.val ≠ curveTrace b.val.val := by
    intro he
    simp [actualCurveTraceIntersectionCount,he] at hTwo
  have hMeet : (curveTrace a.val.val ∩ curveTrace b.val.val).Nonempty := by
    apply Set.not_disjoint_iff_nonempty_inter.mp
    intro he
    have hZero := (actual_curve_intersection_count_zero_iff l a.val b.val).mpr (Or.inr he)
    omega
  rcases actual_intersecting_partial_cut_curves_have_neighbor_or_unique_component A a b hMeet with
    h | hActive
  · obtain ⟨w,haw,hwb⟩ := h
    have h₁ := (actual_curve_intersection_count_zero_iff l a.val w.val).mpr (Or.inr haw)
    have h₂ := (actual_curve_intersection_count_zero_iff l w.val b.val).mpr (Or.inr hwb)
    exact ⟨w,by omega,by omega⟩
  obtain ⟨U,k,ι,j,i,hU,hOld,hi,hEnum⟩ := exists_actual_auxiliary_reference_cut l A D hD hRank a
  let C := actualReferencePantsCut R l P U
  let f := C.classes
  let E := orderedCut Δ (f ∘ ι)
  let c := f (ι j)
  let F := E.erase c
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  let hs := orderedCut_simple Δ (f ∘ ι) (fun t => C.simple (ι t))
  let hd := orderedCut_disjoint Δ (f ∘ ι)
    (fun s t h => C.disjoint (ι s) (ι t) (ι.injective.ne h))
  have hc : c ∈ E := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have haTrace : e '' Classes.trace Δ c = curveTrace a.val.val :=
    (actual_native_reference_trace l U (ι j)).trans hOld
  have hInA (t : Fin k) (ht : f (ι t) ≠ c) : curveTrace (U.axis (ι t)) ∈ A := by
    have hMem := (hEnum (ι t)).mp ⟨t,rfl⟩
    rcases Finset.mem_insert.mp hMem with h | h
    · exfalso
      apply ht
      apply primitive_trace_injective Δ
      apply (Set.image_eq_image (e).injective).mp
      rw [actual_native_reference_trace l U (ι t),haTrace,h]
    · exact h
  have hF : e '' cutTrace Δ F = ⋃ T ∈ A, T := by
    ext x
    constructor
    · rintro ⟨y,⟨c',hc',hy⟩,rfl⟩
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hc'
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hm
      exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hInA t hn,
        actual_native_reference_trace l U (ι t) ▸ mem_image_of_mem e hy⟩⟩
    · intro hx
      obtain ⟨T,hT⟩ := mem_iUnion.mp hx
      obtain ⟨hTA,hxT⟩ := mem_iUnion.mp hT
      have hTU : T ∈ originalPantsCurveTraces U := hU (Finset.mem_insert_of_mem hTA)
      obtain ⟨r,hr⟩ := (mem_originalPantsCurveTraces U T).mp hTU
      obtain ⟨t,rfl⟩ := (hEnum r).mpr (hr.symm ▸ Finset.mem_insert_of_mem hTA)
      have hNeT : T ≠ curveTrace a.val.val := by
        intro he
        have h0 : π₀ (a.val.val.axis 0) ∈ curveTrace a.val.val :=
          mem_image_of_mem _ (mem_range_self 0)
        exact Set.disjoint_left.mp (a.property T hTA) h0 (he.symm ▸ h0)
      have hc' : f (ι t) ≠ c := by
        intro he
        exact hNeT (hr.symm.trans ((actual_native_reference_trace l U (ι t)).symm.trans
          ((congrArg (fun q => e '' Classes.trace Δ q) he).trans haTrace)))
      rw [← hr,← actual_native_reference_trace l U (ι t)] at hxT
      obtain ⟨y,hy,rfl⟩ := hxT
      exact mem_image_of_mem e ⟨_,Finset.mem_erase.mpr
        ⟨hc',Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩⟩,hy⟩
  let a₀ := a.val.val.axis 0
  have ha₀ : a₀ ∈ cutOpen Δ F := by
    intro hF₀
    have hx := hF ▸ mem_image_of_mem e hF₀
    obtain ⟨T,hT⟩ := mem_iUnion.mp hx
    obtain ⟨hTA,hxT⟩ := mem_iUnion.mp hT
    exact Set.disjoint_left.mp (a.property T hTA) (mem_image_of_mem _ (mem_range_self 0)) hxT
  let v₀ := factoryVertex Δ F a₀ ha₀
  let u := originalReferenceCuffCurve U i
  let x := π₀ (u.val.axis 0)
  have hu : ∀ T ∈ A, Disjoint (curveTrace u.val) T := by
    intro T hTA
    obtain ⟨r,hr⟩ := (mem_originalPantsCurveTraces U T).mp (hU (Finset.mem_insert_of_mem hTA))
    exact hr ▸ U.disjoint i r (fun he => hi ((hEnum i).mpr (he ▸
      (hr.symm ▸ Finset.mem_insert_of_mem hTA))))
  let w₀ : ActualSimpleCurveApartFrom A := ⟨u,hu⟩
  have hxA : x ∈ (⋃ T ∈ A, T)ᶜ := by
    intro hx
    obtain ⟨T,hT⟩ := mem_iUnion.mp hx
    obtain ⟨hTA,hxT⟩ := mem_iUnion.mp hT
    exact Set.disjoint_left.mp (hu T hTA) (mem_image_of_mem _ (mem_range_self 0)) hxT
  have hxComp := (hActive w₀) ▸ mem_connectedComponentIn hxA
  have hp₀ := native_ambient_component_contains_original_connected_point l F _ hF a₀ ha₀ hxComp
  rw [factory_image_eq Δ F a₀ ha₀] at hp₀
  have hp : (e).symm x ∈ Classes.trace Δ (f i) := by
    apply (e).injective.mem_set_image.mp
    rw [(e).apply_symm_apply,actual_native_reference_trace l U i]
    exact mem_image_of_mem _ (mem_range_self 0)
  have hq : π a₀ ∈ Classes.trace Δ c :=
    (e).injective.mem_set_image.mp (haTrace.symm ▸ mem_image_of_mem _ (mem_range_self 0))
  have hq₀ : π a₀ ∈ componentImage Δ F v₀ :=
    (componentImage_iff Δ F v₀ ⟨_,ha₀⟩).mpr rfl
  have hPants := actual_pants_cut_boundaryCount_eq_three Δ f C.injective C.simple C.disjoint
    hf β U.stable rfl C.component_count C.component_topology
  obtain ⟨side,hArea⟩ :=
    exists_actual_active_auxiliary_cuff_side Δ f C.injective C.simple C.disjoint
    hf β ι (fun r => (hPants r).symm) j i hi v₀ ((e).symm x) (π a₀) hp hq hp₀ hq₀
  let v := ((globalSideEquiv Δ E hs hd).symm ((orderedCutEquiv Δ (f ∘ ι)
    (C.injective.comp ι.injective)) j,side)).1
  let z := lift Δ E v
  let hz := lift_mem Δ E v
  let B := axisToNative R.val l b.val.val
  have hDiff : Classes.classOf Δ B ≠ c := by
    intro he
    apply hNe
    rw [← haTrace,← he,Classes.trace_classOf,image_image]
    rfl
  have hBSimple : InjOn (π ∘ B.axis) (Ico 0 B.period) := fun _ hu _ hv h =>
    b.val.property hu hv (congrArg e h)
  have hAvoid : ∀ k ∈ E, k ≠ c → Disjoint (π '' range B.axis) (Classes.trace Δ k) := by
    intro k hk hkc
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hk
    apply (disjoint_image_iff (e).injective).mp
    change Disjoint (e '' (π '' range B.axis)) (e '' Classes.trace Δ (f (ι t)))
    rw [actual_native_reference_trace l U (ι t),image_image]
    exact b.property _ (hInA t hkc)
  have hTwoB : 2 ≤ actualCurveTraceIntersectionCount b.val a.val := by
    rwa [original_partial_cut_count_comm]
  obtain ⟨Q,hQ,hCardQ⟩ := exists_actual_geodesic_intersection_times l b.val a.val hNe.symm 0
  obtain ⟨s,hsQ,t,htQ,hst⟩ := Finset.one_lt_card.mp (hCardQ.symm ▸ hTwoB)
  have hNative (r : ℝ) (hr : r ∈ Q) :
      (π ∘ B.axis) r ∈ Classes.trace Δ c ∧ r ∈ Ico 0 B.period :=
    ⟨(e).injective.mem_set_image.mp (haTrace.symm ▸ ((hQ r).mp hr).2),
      by
        change r ∈ Ico 0 b.val.val.period
        simpa only [zero_add] using ((hQ r).mp hr).1⟩
  have hTwoNative : ¬ ((π ∘ B.axis) ⁻¹' Classes.trace Δ c ∩ Ico 0 B.period).Subsingleton :=
    fun h => hst (h (hNative s hsQ) (hNative t htQ))
  obtain ⟨s,t,u₀,u₁,hst,hShort,hInterior,hSimple,hu₀,hu₁,hm,hVertex⟩ :=
    exists_actual_crossing_arc_in_signed_incident_chamber Δ E hs hd c hc side B hDiff
      hBSimple hAvoid hTwoNative
  let y := b.val.val.axis ((s+t)/2)
  have hImage : ambientComponentImage Δ E y = ambientComponentImage Δ E z := by
    have hzV : factoryVertex Δ E z hz = v := GlobalFactory.lift_component Δ E v
    have hyV : factoryVertex Δ E y hm = v := hVertex
    rw [factory_image_eq Δ E y hm,factory_image_eq Δ E z hz,hyV,hzV]
  have hAreaEq : (OrbitSurface.area (pieceGroup Δ E y) (imageDomain (pieceGroup Δ E y)
      (pieceDomain Δ E y))).toReal =
      (OrbitSurface.area (pieceGroup Δ E z) (imageDomain (pieceGroup Δ E z)
        (pieceDomain Δ E z))).toReal := by
    rw [pieceDomain_area_eq_ambientComponentImage Δ E y hm,
      pieceDomain_area_eq_ambientComponentImage Δ E z hz,hImage]
  have hGen := genus_eq_of_same_ambientComponentImage Δ hf E E y z hm hz hs hd hs hd hImage
  let V := originalSimpleCurveOfNativeCuff l c (hs c hc)
  have hV : curveTrace V.val = curveTrace a.val.val :=
    (originalSimpleCurveOfNativeCuff_trace l c (hs c hc)).trans haTrace
  have hCount (w : ActualSimpleOriginalCurve R.val) :
      actualCurveTraceIntersectionCount w V = actualCurveTraceIntersectionCount w a.val := by
    simp only [actualCurveTraceIntersectionCount,hV]
  have hCount' : actualCurveTraceIntersectionCount V b.val =
      actualCurveTraceIntersectionCount a.val b.val := by
    simp only [actualCurveTraceIntersectionCount,hV]
  have hCuff : c = Classes.classOf Δ (axisToNative R.val l a.val.val) := by
    apply primitive_trace_injective Δ
    apply (Set.image_eq_image (e).injective).mp
    rw [haTrace,Classes.trace_classOf,image_image]
    rfl
  have hApart : Disjoint ((π₀ ∘ b.val.val.axis) '' Ioo s t) (curveTrace V.val) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨r,hr,rfl⟩ hx
    rw [hV,← haTrace] at hx
    exact hInterior r hr ⟨c,hc,(e).injective.mem_set_image.mp hx⟩
  have hInj : InjOn (π₀ ∘ b.val.val.axis) (Icc s t) := by
    intro u hu v hv he
    apply hSimple hu hv
    exact (e).injective he
  have hResult : ∃ w : ActualSimpleOriginalCurve R.val,
      actualCurveTraceIntersectionCount w a.val < actualCurveTraceIntersectionCount a.val b.val ∧
      actualCurveTraceIntersectionCount w b.val < actualCurveTraceIntersectionCount a.val b.val ∧
      ∀ k ∈ F, Disjoint (curveTrace w.val) (e '' Classes.trace Δ k) := by
    by_cases hShore : cutLiftSide Δ y c u₀ = cutLiftSide Δ y c u₁
    · obtain ⟨J,_,_,_,hSeg⟩ := actual_same_shore_return_at_consecutive_phase Δ E hs hd c hc
        b.val.val.axis b.val.val.isometry s t hst u₀ u₁ hu₀ hu₁ hInterior hSimple hShore
      have hAreaY : 2 * Real.pi < (OrbitSurface.area (pieceGroup Δ E y)
          (imageDomain (pieceGroup Δ E y) (pieceDomain Δ E y))).toReal ∨
          (OrbitSurface.area (pieceGroup Δ E y) (imageDomain (pieceGroup Δ E y)
            (pieceDomain Δ E y))).toReal = 2 * Real.pi ∧
          (OriginalBD.borderedGeometry Δ E y hm hf hs hd).genus = 1 := by
        rw [hAreaEq,hGen]
        exact hArea
      obtain ⟨w,hw,hwb,hW⟩ := actual_same_shore_surgery_descends l E hs hd y hm hf hAreaY
        a.val b.val hNe c hc hCuff J s hSeg
      refine ⟨w,by omega,hwb,?_⟩
      intro k hk
      rw [← show e '' (π '' range w.val.axis) = curveTrace w.val by rw [image_image]; rfl]
      exact Set.disjoint_image_of_injective (e).injective (hW k (Finset.mem_erase.mp hk).2)
    · obtain ⟨w,hw,hwb,hW⟩ := actual_opposite_shore_surgery_descends l E hs hd c hc b.val
        hAvoid s t hst hShort u₀ u₁ hu₀ hu₁ hShore hApart hInj
      rw [hCount w] at hw
      rw [hCount'] at hwb
      refine ⟨w,by omega,hwb,?_⟩
      intro k hk
      exact hW k (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1
  obtain ⟨w,hw,hwb,hAway⟩ := hResult
  have hwA : ∀ T ∈ A, Disjoint (curveTrace w.val) T := by
    intro T hTA
    apply Set.disjoint_left.mpr
    intro x hxw hxT
    have hx := hF.symm ▸ mem_iUnion.mpr ⟨T,mem_iUnion.mpr ⟨hTA,hxT⟩⟩
    obtain ⟨y,⟨k,hk,hy⟩,rfl⟩ := hx
    exact Set.disjoint_left.mp (hAway k hk) hxw (mem_image_of_mem e hy)
  exact ⟨⟨w,hwA⟩, (original_partial_cut_count_comm a.val w).symm ▸ hw,hwb⟩

/-- All original reference pants systems are joined by genuine geometric
A/S moves on the same original marked hyperbolic surface. -/
theorem actual_geometric_reference_pants_paths (D E : ReferencePants R P g) :
    Relation.ReflTransGen (OriginalGeometricPantsMove l) D E :=
  actual_reference_pants_paths_of_higher_intersection_surgery l
    (actual_partial_cut_higher_intersection_surgery l) ∅ D E
    (Finset.empty_subset _) (Finset.empty_subset _)

end WP.V5.BoundaryRelabelProposal
