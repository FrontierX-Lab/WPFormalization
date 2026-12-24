import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalPlanarCapFibres
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NativeRootedCapOmission
import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.NativeMixedCap
import Papers.WP.Proof.Local.ActualCutComponentFamily.Peripheral

/-! Every original planar window contributes its full physical cap area,
by identifying the corresponding component of the same actual cut. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1 WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.LiteralCutTransplant
open WP.V5.Stage1.CarrierCut WP.RandomGeometry
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.FiniteCut GlobalFactory MarkedCut
open WP.V5.RawFibre WP.V5.Task2.CriticalMoving.Joint WP.V5.Local.Statements
open WP.V5.Local.WordGraphBorel WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.V5.ActualCutFibre
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel.FiniteCut.RegionCompletion

open scoped Classical in
private theorem planar_vertex_of_one_waist {n j : ℕ} (D : MulticurveCutData n 1)
    (hConn : D.ConnectedWithin Finset.univ) (hPlanar : planarClass (j + 2) D) :
    D.components = 2 ∧ ∃ a : Fin D.components, D.genus a = 0 ∧ cuspCount D a = j + 2 := by
  obtain ⟨S,⟨U,hSide,hGenus,hCusp⟩,hCard⟩ := hPlanar
  have hCount := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  have hInside := Finset.card_pos.mpr hSide.1
  have hOutside := Finset.card_pos.mpr hSide.2.1
  have hBound := OneEdgeCut.components_le_two D hConn
  simp only [Finset.card_univ, Fintype.card_fin] at hCount
  have hTwo : D.components = 2 := by omega
  have hSmall : U.card ≤ 1 := by omega
  obtain ⟨a, ha⟩ := hSide.1
  have hU : U = {a} := by
    apply Finset.coe_injective
    simpa only [Finset.coe_singleton] using
      (Finset.card_le_one_iff_subsingleton.mp hSmall).eq_singleton_of_mem ha
  subst U
  have hGenusZero : D.genus a = 0 := by
    simp only [MulticurveCutData.SideGenus, OneEdgeCut.singleton_internal_empty D hConn hTwo,
      Finset.card_empty, Finset.card_singleton, Finset.sum_singleton, Nat.add_zero] at hGenus
    omega
  refine ⟨hTwo, a, hGenusZero, ?_⟩
  rw [← hCard, ← hCusp]
  simpa only [Finset.sum_singleton] using (selected_cusps_eq_sum D {a}).symm


open scoped Classical in
private theorem cap_componentImage_eq_componentIn
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (p : complement Δ F) :
    componentImage Δ F (ConnectedComponents.mk p) =
      connectedComponentIn (complement Δ F) p.val := by
  ext z
  by_cases hz : z ∈ complement Δ F
  · rw [componentImage_iff Δ F _ ⟨z,hz⟩, ConnectedComponents.coe_eq_coe',
      connectedComponentIn_eq_image p.property]
    let q : complement Δ F := ⟨z,hz⟩
    change _ ↔ q.val ∈ Subtype.val '' connectedComponent p
    rw [Subtype.val_injective.mem_set_image]
  · exact iff_of_false (fun h => hz (ambient_image_subset Δ F _ h))
      (fun h => hz (connectedComponentIn_subset _ _ h))

open scoped Classical in
private theorem cap_orderedCut_complement
    (Δ : Subgroup SL(2, ℝ)) (κ : Fin 1 → Classes.Primitive Δ) :
    complement Δ (orderedCut Δ κ) = (Classes.trace Δ (κ 0))ᶜ := by
  have hκ : κ = fun _ => κ 0 := funext fun i => congrArg κ (Subsingleton.elim i 0)
  change (cutTrace Δ (orderedCut Δ κ))ᶜ = _
  rw [show orderedCut Δ κ = orderedCut Δ (fun i => κ 0) by rw [← hκ]]
  ext z
  simp [cutTrace, orderedCut]

set_option maxHeartbeats 0 in
-- The labelled cut area uses the component equivalence and boundary slot count.
open scoped Classical in
private theorem numbered_planar_cap_component_area
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (κ : Fin 1 → Classes.Primitive Δ) (hi : Function.Injective κ)
    (hSimple : ∀ i, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ ∘
      (Classes.representative Δ (κ i)).axis) (Ico 0 (Classes.length Δ (κ i))))
    (hDisj : ∀ i i', i ≠ i' → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ i')))
    (hFinite : WP.Geometry.HyperbolicModel.OrbitSurface.area Δ univ ≠ ⊤)
    {n : ℕ} (β : Fin n ≃ ParabolicCuspClass Δ) (j : ℕ)
    (a : Fin (cutData Δ κ hi hSimple hDisj hFinite β).components)
    (hTwo : (cutData Δ κ hi hSimple hDisj hFinite β).components = 2)
    (hGenus : (cutData Δ κ hi hSimple hDisj hFinite β).genus a = 0)
    (hCusps : cuspCount (cutData Δ κ hi hSimple hDisj hFinite β) a = j + 2) :
    WP.Geometry.HyperbolicModel.OrbitSurface.area Δ
      (componentImage Δ (orderedCut Δ κ) ((componentEquiv Δ κ hi hSimple hDisj hFinite β).symm a)) =
      ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) := by
  let D := cutData Δ κ hi hSimple hDisj hFinite β
  let hConn := cut_connected Δ κ hi hSimple hDisj hFinite β
  have hSlots : slotCount D a = 1 := by
    obtain ⟨v,hv⟩ := WP.Critical.CutGraphData.edgeVertex_surjective D (by norm_num) hConn a
    unfold slotCount
    rw [show Finset.univ.filter (fun q : Fin 1 × Fin 2 => D.edgeVertex q = a) = {v} by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => OneEdgeCut.edgeVertex_injective D hConn hTwo (h.trans hv.symm),
        fun h => h.symm ▸ hv⟩, Finset.card_singleton]
  apply (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top hFinite (measure_mono (subset_univ _)))
    ENNReal.ofReal_ne_top).mp
  have hArea := native_cut_component_area_real Δ κ hi hSimple hDisj hFinite β a
  change (WP.Geometry.HyperbolicModel.OrbitSurface.area Δ
    (componentImage Δ (orderedCut Δ κ)
      ((componentEquiv Δ κ hi hSimple hDisj hFinite β).symm a))).toReal =
    2 * Real.pi * (2 * (D.genus a : ℝ) + (D.boundaryCount a : ℝ) - 2) at hArea
  rw [hArea, boundaryCount_eq D, hSlots, hCusps, hGenus, ENNReal.toReal_ofReal (by positivity)]
  push_cast
  ring

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB)
  {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "B₀" => A.model g n X
local notation "Γ₀" => SB.group g n hs X
local notation "l₀" => CoherentLift.chosenWPLift W0 g n hs X
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection (l₀).group
local notation "μ" => WP.Geometry.HyperbolicModel.OrbitSurface.area (l₀).group
open scoped Classical in
local instance : DiscreteTopology (l₀).group := CoherentLift.source_lift_discrete (B₀).surface l₀
open scoped Classical in
local instance : IsCancelSMul (l₀).group ℍ := CoherentLift.source_lift_free (B₀).surface l₀

set_option maxHeartbeats 0 in
-- Identify the labelled component of the original cut before comparing areas.
open scoped Classical in
/-- An enumerated planar one-waist cut contains an actual component with
the exact planar cap area. The indicated component uses the designated
planar vertex of the same physical cut. -/
theorem original_planar_cap_has_component_of_exact_area
    (j : ℕ) (L : ℝ) (s : OriginalPlanarCapWindow A hc W0 hs X j L) :
    ∃ q : WP.Geometry.HyperbolicModel.OrbitSurface (l₀).group,
      q ∉ Classes.trace (l₀).group (nativeTuple B₀ (hc g n X) l₀ s.val 0) ∧
      μ (connectedComponentIn
        (Classes.trace (l₀).group (nativeTuple B₀ (hc g n X) l₀ s.val 0))ᶜ q) =
          ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) := by
  let κ := nativeTuple B₀ (hc g n X) l₀ s.val
  let hi := nativeTuple_injective B₀ (hc g n X) l₀ s.val
  let hSimple := nativeTuple_simple B₀ (hc g n X) l₀ s.val
  let hDisj := nativeTuple_disjoint B₀ (hc g n X) l₀ s.val
  let hFinite := CoherentLift.source_lift_finite_area (B₀).surface (hc g n X) l₀
  let β := sourceCuspEquivAtWPLift W0 g n hs X
  let D := cutData (l₀).group κ hi hSimple hDisj hFinite β
  let F := orderedCut (l₀).group κ
  let e : Components (l₀).group F ≃ Fin D.components :=
    componentEquiv (l₀).group κ hi hSimple hDisj hFinite β
  have hConn : D.ConnectedWithin Finset.univ := descriptor_connected B₀ (hc g n X) l₀ β s.val
  obtain ⟨hTwo,a,hGenus,hCusps⟩ := planar_vertex_of_one_waist D hConn s.property
  obtain ⟨p,hp⟩ := Quotient.exists_rep (e.symm a)
  have hTrace : complement (l₀).group F = (Classes.trace (l₀).group (κ 0))ᶜ :=
    cap_orderedCut_complement (l₀).group κ
  change ConnectedComponents.mk p = e.symm a at hp
  have hP : p.val ∉ Classes.trace (l₀).group (κ 0) := hTrace.le p.property
  refine ⟨p.val,hP,?_⟩
  have hImage : componentImage (l₀).group F (e.symm a) =
      connectedComponentIn (Classes.trace (l₀).group (κ 0))ᶜ p.val := by
    rw [← hp, cap_componentImage_eq_componentIn]
    exact congrArg (fun U => connectedComponentIn U p.val) hTrace
  rw [← hImage]
  exact numbered_planar_cap_component_area (l₀).group κ hi hSimple hDisj hFinite β
    j a hTwo hGenus hCusps

set_option maxHeartbeats 0 in
-- The lifted and projected cap areas use the ambient quotient measure.
open scoped Classical in
/-- Each original planar one-waist cap fibre contributes its full area
once the ambient area exceeds two caps of this type. The canonical native
quotient identification supplies the area transport directly. -/
theorem original_planar_cap_fibre_area_eq_native
    (j : ℕ) (L : ℝ) (s : OriginalPlanarCapWindow A hc W0 hs X j L)
    (hA : 2 * ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) < area Γ₀ univ) :
    area Γ₀ (originalPlanarCapFibre A hc W0 hs X j L s) =
      ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) := by
  obtain ⟨q,hq,hqArea⟩ := original_planar_cap_has_component_of_exact_area A hc W0 hs X j L s
  let c := nativeTuple B₀ (hc g n X) l₀ s.val 0
  let U := connectedComponentIn (Classes.trace (l₀).group c)ᶜ q
  let T := nativeCapInteriorAtArea (l₀).group c (ENNReal.ofReal (2*Real.pi*((j : ℝ) + 1)))
  have hU : U ⊆ T := fun _ hy => mem_iUnion.mpr ⟨⟨q,hq,hqArea⟩,hy⟩
  have hMP := WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving Γ₀ l₀
  have hEmb : MeasurableEmbedding (liftForward Γ₀ l₀) :=
    (liftHomeomorph Γ₀ l₀).toMeasurableEquiv.measurableEmbedding
  change area Γ₀ (liftForward Γ₀ l₀ '' T) = _
  rw [← hMP.map_eq, hEmb.map_apply, (liftForward_bijective Γ₀ l₀).injective.preimage_image]
  apply le_antisymm
  · apply nativeCapInteriorAtArea_measure_le (l₀).group c
      (nativeTuple_simple B₀ (hc g n X) l₀ s.val 0)
    rwa [actual_lift_total_area Γ₀ l₀, ← two_mul]
  · exact hqArea.symm.trans_le (measure_mono hU)

open scoped Classical in
/-- The original planar cap area statement on the model supplying
classical quotient geometry. -/
theorem original_planar_cap_fibre_area_eq (_C : QuotientClassicalGeometry)
    (j : ℕ) (L : ℝ) (s : OriginalPlanarCapWindow A hc W0 hs X j L)
    (hA : 2 * ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) < area Γ₀ univ) :
    area Γ₀ (originalPlanarCapFibre A hc W0 hs X j L s) =
      ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) :=
  original_planar_cap_fibre_area_eq_native A hc W0 hs X j L s hA

set_option maxHeartbeats 0 in
-- Recovering the original root uses dependent cut descriptors and cusp fibres.
open scoped Classical in
/-- The original planar-window fibre has the reverse native root readout.
In particular its unique small component has the same actual cusp classes
as the planar vertex of the original physical cut. -/
theorem original_planar_cap_fibre_yields_native_root
    (j : ℕ) (L : ℝ) (s : OriginalPlanarCapWindow A hc W0 hs X j L)
    (hA : 2 * ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) < area Γ₀ univ)
    (a : NativeAxialPrimitive Γ₀)
    (ha : nativeAxialClass Γ₀ l₀ a = nativeTuple B₀ (hc g n X) l₀ s.val 0)
    (z : ℍ) (hz : projection Γ₀ z ∈ originalPlanarCapFibre A hc W0 hs X j L s) :
    ∃ hzW : z ∉ translatedAxis Γ₀ a.val,
      let p : WaistSideRoot := ⟨((Γ₀,a.val),z),a.property.1.1,a.property.2,hzW⟩
      hasSimpleWaistTrace Γ₀ a.val ∧ waistSeparates p ∧
      (hasAtLeastCuspClasses (waistSideGroup p) (j + 2) ∧
        ¬ hasAtLeastCuspClasses (waistSideGroup p) (j+3)) ∧
      waistOpenSideArea Γ₀ a.val z = ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) := by
  let κ := nativeTuple B₀ (hc g n X) l₀ s.val
  let hi := nativeTuple_injective B₀ (hc g n X) l₀ s.val
  let hSimple := nativeTuple_simple B₀ (hc g n X) l₀ s.val
  let hDisj := nativeTuple_disjoint B₀ (hc g n X) l₀ s.val
  let hFinite := CoherentLift.source_lift_finite_area (B₀).surface (hc g n X) l₀
  let β := sourceCuspEquivAtWPLift W0 g n hs X
  let F := orderedCut (l₀).group κ
  let D := cutData (l₀).group κ hi hSimple hDisj hFinite β
  let e := componentEquiv (l₀).group κ hi hSimple hDisj hFinite β
  let c := κ 0
  let capArea := ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1))
  have hTrace : Classes.trace (l₀).group c = π '' axisSet a.val := by
    change Classes.trace (l₀).group (κ 0) = _
    rw [show κ 0 = nativeAxialClass Γ₀ l₀ a from ha.symm]
    exact nativeAxialClass_trace Γ₀ l₀ a
  have hConn := cut_connected (l₀).group κ hi hSimple hDisj hFinite β
  obtain ⟨hTwo, vCap, hGenus, hCusp⟩ := planar_vertex_of_one_waist D hConn s.property
  have hPlanarArea := numbered_planar_cap_component_area (l₀).group κ hi hSimple hDisj hFinite β
    j vCap hTwo hGenus hCusp
  have hz' : π z ∈ nativeCapInteriorAtArea (l₀).group c capArea :=
    (liftHomeomorph Γ₀ l₀).injective.mem_set_image.mp hz
  obtain ⟨y,hy⟩ := mem_iUnion.mp hz'
  have hzNo : π z ∉ Classes.trace (l₀).group c := connectedComponentIn_subset _ _ hy
  have hAreaZ : μ (connectedComponentIn (Classes.trace (l₀).group c)ᶜ (π z)) = capArea :=
    (congrArg μ (connectedComponentIn_eq hy).symm).trans y.property.2
  have hzW := (projection_avoids_original_trace_iff Γ₀ l₀ a.val c hTrace z).mp hzNo
  let p : WaistSideRoot := ⟨((Γ₀,a.val),z),a.property.1.1,a.property.2,hzW⟩
  have hS : hasSimpleWaistTrace Γ₀ a.val :=
    (nativeAxialClass_simple_iff Γ₀ l₀ a).mpr (ha.symm ▸ hSimple 0)
  have hF : F = rootedOriginalCut p l₀ a.property.1 :=
    orderedCut_eq_rootedOriginalCut p l₀ a.property.1 κ ha.symm
  have hzF : z ∈ cutOpen (l₀).group F := hF.symm ▸ rootedOriginalCut_mem_open p l₀ a.property.1
  let v := ConnectedComponents.mk (⟨π z,hzF⟩ : complement (l₀).group F)
  have hv : e v = vCap := by
    obtain ⟨q,hq⟩ := Quotient.exists_rep (e.symm vCap)
    change ConnectedComponents.mk q = e.symm vCap at hq
    have hComp := cap_orderedCut_complement (l₀).group κ
    have hqNo : q.val ∉ Classes.trace (l₀).group c := hComp.le q.property
    have hQComp : componentImage (l₀).group F (e.symm vCap) =
        connectedComponentIn (Classes.trace (l₀).group c)ᶜ q.val := by
      rw [← hq, cap_componentImage_eq_componentIn]
      exact congrArg (fun U => connectedComponentIn U q.val) hComp
    have hQArea : μ (connectedComponentIn (Classes.trace (l₀).group c)ᶜ q.val) = capArea :=
      (congrArg μ hQComp).symm.trans hPlanarArea
    have hLarge : capArea + capArea < μ univ := by
      rw [actual_lift_total_area Γ₀ l₀, ← two_mul]
      exact hA
    have hSame := native_small_cap_sides_eq (l₀).group c (hSimple 0) capArea hLarge
      (π z) q.val hzNo hqNo hAreaZ hQArea
    have hMem : π z ∈ componentImage (l₀).group F (e.symm vCap) := by
      rw [hQComp, ← hSame]
      exact mem_connectedComponentIn hzNo
    have he := (componentImage_iff (l₀).group F (e.symm vCap) ⟨π z,hzF⟩).mp hMem
    exact (congrArg e he).trans (e.apply_symm_apply vCap)
  have hArea : waistOpenSideArea Γ₀ a.val z = capArea :=
    (waistOpenSideArea_eq_area Γ₀ l₀ a.val a.property.1.1 a.property.2 z).trans
      ((original_waist_open_side_area Γ₀ l₀ a.val c hTrace z hzNo).trans hAreaZ)
  have hSep : waistSeparates p := by
    have hLen : Classes.length (l₀).group c ≤ L := by
      rw [show c = CoherentLift.primitiveEquiv (B₀).surface (hc g n X) (B₀).curves
          l₀ (s.val.val 0) from rfl,
        CoherentLift.primitiveEquiv_length]
      exact s.val.property.2.2.2 0
    obtain ⟨σ,hσ,hSame⟩ := original_simple_waist_window A hc W0 hs X c L hLen (hSimple 0)
    change descriptor B₀ (hc g n X) l₀ β σ =
      singletonWaistCutData (l₀).group c (hSimple 0) hFinite β at hSame
    have hWin : σ = s.val := Subtype.ext (funext fun i => by
      rw [Fin.eq_zero i]
      exact (CoherentLift.primitiveEquiv (B₀).surface (hc g n X) (B₀).curves l₀).injective hσ)
    have hTwo' : (singletonWaistCutData (l₀).group c (hSimple 0) hFinite β).components = 2 := by
      rw [← hSame,hWin]
      exact hTwo
    exact native_waist_separates_of_cut_components_two Γ₀ l₀ a.val a.property.1 a.property.2 c
      hTrace (hSimple 0) hFinite β hTwo' z hzW
  let hSF := orderedCut_simple (l₀).group κ hSimple
  let hDF := orderedCut_disjoint (l₀).group κ hDisj
  have hCuspCard :=
    cusp_fiber_card_eq_of_sameImage (l₀).group κ hi hSimple hDisj hFinite β v F z hzF
    hSF hDF (componentImage_eq_ambient_of_root (l₀).group F v z hzF rfl)
  change Nat.card {i : Fin n // D.cuspVertex i = e v} =
    Nat.card (ParabolicCuspClass (pieceGroup (l₀).group F z)) at hCuspCard
  rw [hv,Nat.card_eq_fintype_card] at hCuspCard
  have hCuspSide : Nat.card (ParabolicCuspClass (pieceGroup (l₀).group F z)) = j + 2 := by
    rw [← hCuspCard, ← WP.V5.Local.CutSlot.cuspCount_eq D vCap]
    exact hCusp
  let K := cutSurface Γ₀ l₀ F z
  let lK := cutLift Γ₀ l₀ F z
  have hK : K = waistSideGroup p := by
    change cutSurface Γ₀ l₀ F z = _
    rw [hF]
    exact actual_singleton_cutSurface_eq_waistSide p l₀ _ (nativeAxialClass_trace Γ₀ l₀ a)
  have hLift := cutLift_group Γ₀ l₀ F z
  let : Finite (ParabolicCuspClass lK.group) :=
    hLift.symm ▸ finite_finiteCutCuspClasses (l₀).group F z hzF hFinite
  let : DiscreteTopology lK.group := CoherentLift.lift_discrete (Deck K) lK
  let := CoherentLift.native_free_of_torsionFree (Deck K) K.property.2
  let : IsCancelSMul lK.group ℍ := CoherentLift.lift_free (Deck K) lK
  let βK : Fin (j + 2) ≃ ParabolicCuspClass lK.group :=
    (Finite.equivFinOfCardEq (hLift.symm ▸ hCuspSide)).symm
  let per := WP.V5.CutComponentFamily.nativePeripheral K lK βK
  have hCount (m : ℕ) : hasAtLeastCuspClasses (waistSideGroup p) m ↔ m ≤ j + 2 := by
    rw [← hK]
    exact hasAtLeastCuspClasses_iff_of_peripherals K m per
  exact ⟨hzW,hS,hSep,⟨(hCount _).mpr le_rfl, fun h => by have := (hCount _).mp h; omega⟩,hArea⟩

set_option maxHeartbeats 0 in
-- The equivalence elaborates both descriptions of the original rooted waist.
open scoped Classical in
/-- Exact pointwise incidence of the original native root test with its
actual finite planar catalogue. The test can keep a chosen intrinsic
screen, its depth truncation, and the lower endpoint of the waist window. -/
theorem original_cap_root_test_iff_planar_window
    (accepts : WaistSideRoot → Prop) (j : ℕ) (d L : ℝ)
    (hA : 2 * ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) < area Γ₀ univ)
    (a : NativeAxialPrimitive Γ₀) (z : ℍ) :
    nativeOpenCapRootWaistAt accepts j d L z Γ₀ a.val ↔
      d ≤ pslWaistLength a.val ∧
      ∃ s : OriginalPlanarCapWindow A hc W0 hs X j L,
        nativeTuple B₀ (hc g n X) l₀ s.val 0 = nativeAxialClass Γ₀ l₀ a ∧
        projection Γ₀ z ∈ originalPlanarCapFibre A hc W0 hs X j L s ∧
        ∃ hz : z ∉ translatedAxis Γ₀ a.val,
          accepts ⟨((Γ₀,a.val),z),a.property.1.1,a.property.2,hz⟩ := by
  constructor
  · rintro ⟨p,hp,_,hS,_,hLength,hCusps,hArea,hAccept⟩
    have hz := p.property.2.2
    rw [hp] at hz
    have hP : p = (⟨((Γ₀,a.val),z),a.property.1.1,a.property.2,hz⟩ : WaistSideRoot) :=
      Subtype.ext hp
    rw [hP] at hS hLength hCusps hArea hAccept
    obtain ⟨s,hsame,hMember⟩ := original_wp_cap_mem_planar_fibre A hc W0 hs X a z hz hS j L
      hLength.2 hArea hCusps
    exact ⟨hLength.1,s,hsame,hMember,hz,hAccept⟩
  · rintro ⟨hd,s,hSame,hMem,hz,hAccept⟩
    obtain ⟨hzW,hS,hSep,hCusps,hArea⟩ :=
      original_planar_cap_fibre_yields_native_root A hc W0 hs X j L s hA a hSame.symm z hMem
    have hLen : pslWaistLength a.val ≤ L := by
      rw [← nativeAxialClass_length Γ₀ l₀ a, ← hSame]
      change Classes.length (l₀).group
        (CoherentLift.primitiveEquiv (B₀).surface (hc g n X) (B₀).curves l₀ (s.val.val 0)) ≤ L
      rw [CoherentLift.primitiveEquiv_length]
      exact s.val.property.2.2.2 0
    exact ⟨⟨((Γ₀,a.val),z),a.property.1.1,a.property.2,hzW⟩,rfl,
      a.property.1,hS,hSep,⟨hd,hLen⟩,hCusps,hArea,hAccept⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
