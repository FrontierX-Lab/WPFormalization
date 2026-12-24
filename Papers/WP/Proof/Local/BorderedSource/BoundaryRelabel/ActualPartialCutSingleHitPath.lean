import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceSingleCrossingCuff
import Papers.WP.Proof.Geometry.ActualCoarsePantsRank
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsCutTrivalence

/-! On the actual retained cut, a single intersection yields a true
original curve path whenever at least two cuffs remain to be chosen. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.MarkedReference WP.V5.Local.CoreEndsDictionary
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open FiniteCut.GlobalFactory ConvexDomain IntrinsicBoundary RegionCompletion
open WP.V5.Spectral.ActualCuspCountProof

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Δ" => l.group
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
local notation "π₀" => projection R.val
local notation "e" => WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph R.val l
local notation "m" => pantsDimension g n

private theorem original_reference_trace_distinct (D : ReferencePants R P g) :
    Function.Injective (fun i : Fin m => curveTrace (D.axis i)) := by
  intro i j hEq
  by_contra hNe
  let x := π₀ ((D.axis i).axis 0)
  have hx : x ∈ curveTrace (D.axis i) := mem_image_of_mem _ (mem_range_self 0)
  change curveTrace (D.axis i) = curveTrace (D.axis j) at hEq
  exact Set.disjoint_left.mp (D.disjoint i j hNe) hx (hEq ▸ hx)

/-- The original quotient transports membership in the connected component
of a retained-cut complement to the same ambient native chamber. -/
theorem native_ambient_component_contains_original_connected_point
    (F : Finset (Classes.Primitive Δ)) (S : Set (OrbitSurface R.val))
    (hS : e '' cutTrace Δ F = S) (z : ℍ) (hz : z ∈ cutOpen Δ F)
    {x : OrbitSurface R.val} (hx : x ∈ connectedComponentIn Sᶜ (π₀ z)) :
    (e).symm x ∈ ambientComponentImage Δ F z := by
  have hSS : (e).symm '' Sᶜ ⊆ (cutTrace Δ F)ᶜ := by
    rintro _ ⟨y,hy,rfl⟩ hyF
    apply hy
    rw [← hS]
    exact ⟨(e).symm y,hyF,(e).apply_symm_apply y⟩
  have hzS : π₀ z ∈ Sᶜ := by
    rw [← hS]
    exact fun h => hz ((e).injective.mem_set_image.mp h)
  have hMap := (e).symm.continuous.continuousOn.mapsTo_connectedComponentIn hzS hx
  have hNative : (e).symm x ∈ connectedComponentIn ((cutTrace Δ F)ᶜ) (π z) := by
    rw [show (e).symm (π₀ z) = π z from (e).symm_apply_apply (π z)] at hMap
    exact connectedComponentIn_mono _ hSS hMap
  rw [connectedComponentIn_eq_image (show π z ∈ (cutTrace Δ F)ᶜ from hz)] at hNative
  obtain ⟨v,hv,he⟩ := hNative
  rw [← he]
  exact (ambient_image_component Δ F z hz v).mpr (ConnectedComponents.coe_eq_coe'.mpr hv)

include l in
/-- The physical single-crossing step under an arbitrary original partial
cut fits the disjoint-curve graph when at least two original cuffs remain. -/
theorem actual_partial_cut_single_hit_curve_path
    (A : Finset (Set (OrbitSurface R.val))) (D : ReferencePants R P g)
    (hD : A ⊆ originalPantsCurveTraces D) (hRank : A.card + 2 ≤ m)
    (a b : ActualSimpleCurveApartFrom A)
    (hOne : actualCurveTraceIntersectionCount a.val b.val = 1) :
    Relation.ReflTransGen (fun x y : ActualSimpleCurveApartFrom A =>
      ActualCurveTraceStep x.val y.val) a b := by
  classical
  rcases actual_partial_cut_curve_path_or_unique_active_component A a b with h | hActive
  · exact h
  let I := {i : Fin m // curveTrace (D.axis i) ∈ A}
  let r := Fintype.card I
  let q : I ≃ Fin r := Fintype.equivFin I
  let ι : Fin r ↪ Fin m := q.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hrange (i : Fin m) : i ∈ range ι ↔ curveTrace (D.axis i) ∈ A := by
    constructor
    · rintro ⟨j,rfl⟩
      exact (q.symm j).property
    · intro hi
      exact ⟨q ⟨i,hi⟩,congrArg Subtype.val (q.symm_apply_apply ⟨i,hi⟩)⟩
  have hr : r = A.card := by
    let f : I → ↥A := fun i => ⟨curveTrace (D.axis i.val),i.property⟩
    have hf : Function.Bijective f := by
      refine ⟨fun i j h => Subtype.ext (original_reference_trace_distinct D
        (congrArg Subtype.val h)),?_⟩
      intro T
      obtain ⟨i,hi⟩ := (mem_originalPantsCurveTraces D T.val).mp (hD T.property)
      exact ⟨⟨i,hi.symm ▸ T.property⟩,Subtype.ext hi⟩
    exact (Fintype.card_congr (Equiv.ofBijective f hf)).trans (Fintype.card_coe A)
  have hOmitCount : 2 ≤ (Finset.univ.filter (fun i : Fin m => i ∉ range ι)).card := by
    let V := Finset.univ.filter (fun i : Fin m => i ∈ range ι)
    have hCard : V.card = r := by
      let f : Fin r ≃ ↥V := (Equiv.ofInjective ι ι.injective).trans
        (Set.equivOfEq (by ext i; simp [V]))
      simpa only [Fintype.card_fin, Fintype.card_coe] using (Fintype.card_congr f).symm
    have hSum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i => i ∈ range ι)
    change V.card + _ = _ at hSum
    rw [hCard,Finset.card_univ,Fintype.card_fin] at hSum
    omega
  let C := actualReferencePantsCut R l P D
  let f := C.classes
  let F := orderedCut Δ (f ∘ ι)
  let U : Set (OrbitSurface R.val) := ⋃ T ∈ A, T
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  let hs := orderedCut_simple Δ (f ∘ ι) (fun i => C.simple (ι i))
  let hd := orderedCut_disjoint Δ (f ∘ ι)
    (fun i j h => C.disjoint (ι i) (ι j) (ι.injective.ne h))
  have hFU : e '' cutTrace Δ F = U := by
    ext x
    constructor
    · rintro ⟨y,⟨c,hc,hy⟩,rfl⟩
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
      exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨(hrange (ι j)).mp ⟨j,rfl⟩,
        actual_native_reference_trace l D (ι j) ▸ mem_image_of_mem e hy⟩⟩
    · intro hx
      obtain ⟨T,hT⟩ := mem_iUnion.mp hx
      obtain ⟨hTA,hxT⟩ := mem_iUnion.mp hT
      obtain ⟨i,hi⟩ := (mem_originalPantsCurveTraces D T).mp (hD hTA)
      obtain ⟨j,rfl⟩ := (hrange i).mpr (hi.symm ▸ hTA)
      rw [← hi,← actual_native_reference_trace l D (ι j)] at hxT
      obtain ⟨y,hy,rfl⟩ := hxT
      exact mem_image_of_mem e ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,hy⟩
  apply actual_reference_single_crossing_curve_path_of_higher_cut l A F hFU hs hd a b hOne
  intro z hz hzAB
  let η := componentEquiv Δ (f ∘ ι) (C.injective.comp ι.injective)
    (fun i => C.simple (ι i)) (fun i j h => C.disjoint (ι i) (ι j) (ι.injective.ne h)) hf β
  let w := η (factoryVertex Δ F z hz)
  have haPre : IsPreconnected (curveTrace a.val.val) := by
    rw [curveTrace,← range_comp]
    exact isPreconnected_range ((continuous_projection R.val).comp a.val.val.isometry.continuous)
  have haAway : curveTrace a.val.val ⊆ Uᶜ := by
    intro x hx hxu
    obtain ⟨T,hT⟩ := mem_iUnion.mp hxu
    obtain ⟨hTA,hxT⟩ := mem_iUnion.mp hT
    exact Set.disjoint_left.mp (a.property T hTA) hx hxT
  have hAcomp : connectedComponentIn Uᶜ (π₀ (a.val.val.axis 0)) =
      connectedComponentIn Uᶜ (π₀ z) := connectedComponentIn_eq
    (haPre.subset_connectedComponentIn (mem_image_of_mem _ (mem_range_self 0)) haAway hzAB.1)
  have hParent (i : Fin m) (hi : i ∉ range ι) :
      nativeOrderedParentLabel Δ f C.injective C.simple C.disjoint hf β ι
        ((cutData Δ f C.injective C.simple C.disjoint hf β).edgeVertex (i,0)) = w := by
    let u := originalReferenceCuffCurve D i
    have huA : ∀ T ∈ A, Disjoint (curveTrace u.val) T := by
      intro T hTA
      obtain ⟨j,hj⟩ := (mem_originalPantsCurveTraces D T).mp (hD hTA)
      exact hj ▸ D.disjoint i j (fun he => hi ((hrange i).mpr (he ▸ (hj.symm ▸ hTA))))
    let c : ActualSimpleCurveApartFrom A := ⟨u,huA⟩
    let x := π₀ (u.val.axis 0)
    have hMem : x ∈ Uᶜ := by
      intro hx
      obtain ⟨T,hT⟩ := mem_iUnion.mp hx
      obtain ⟨hTA,hxT⟩ := mem_iUnion.mp hT
      exact Set.disjoint_left.mp (huA T hTA) (mem_image_of_mem _ (mem_range_self 0)) hxT
    have hComp : x ∈ connectedComponentIn Uᶜ (π₀ z) :=
      ((hActive c).trans hAcomp) ▸ mem_connectedComponentIn hMem
    have hx := native_ambient_component_contains_original_connected_point l F U hFU z hz hComp
    have hxNative : (e).symm x ∈ Classes.trace Δ (f i) := by
      apply (e).injective.mem_set_image.mp
      rw [(e).apply_symm_apply,actual_native_reference_trace l D i]
      exact mem_image_of_mem _ (mem_range_self 0)
    have hOther := actual_removed_pants_cuff_in_coarse_chamber Δ f C.injective C.simple
      C.disjoint hf β ι i hi hxNative
    rw [factory_image_eq Δ F z hz] at hx
    by_contra hn
    apply Set.disjoint_left.mp (componentImages_disjoint Δ F ((η).symm.injective.ne hn)) hOther
    simpa only [w,Equiv.symm_apply_apply] using hx
  have hTwo : 2 ≤ (Finset.univ.filter (fun i : Fin m => i ∉ range ι ∧
      nativeOrderedParentLabel Δ f C.injective C.simple C.disjoint hf β ι
        ((cutData Δ f C.injective C.simple C.disjoint hf β).edgeVertex (i,0)) = w)).card :=
    hOmitCount.trans (Finset.card_le_card (by
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hParent i h⟩))
  have hPants := actual_pants_cut_boundaryCount_eq_three Δ f C.injective C.simple C.disjoint
    hf β D.stable rfl C.component_count C.component_topology
  have hLarge := actual_coarse_chamber_area_large_of_two_removed_pants_cuffs Δ f C.injective
    C.simple C.disjoint hf β ι w (fun i => (hPants i).symm) hTwo
  change 4 * Real.pi ≤ (OrbitSurface.area Δ).real (componentImage Δ F (η.symm w)) at hLarge
  rw [show η.symm w = factoryVertex Δ F z hz from η.symm_apply_apply _,
    ← factory_image_eq Δ F z hz] at hLarge
  let B := OriginalBD.borderedGeometry Δ F z hz hf hs hd
  have hArea : OrbitSurface.area Δ (ambientComponentImage Δ F z) = B.surface.area univ :=
    canonical_area_interior Δ F z hz
  rw [Measure.real_def,hArea,B.gauss_bonnet,ENNReal.toReal_ofReal (by positivity)] at hLarge
  change 2 ≤ B.negativeEuler
  have h : (2 : ℝ) ≤ (B.negativeEuler : ℝ) := by nlinarith only [hLarge,Real.pi_pos]
  exact_mod_cast h

end WP.V5.BoundaryRelabelProposal
