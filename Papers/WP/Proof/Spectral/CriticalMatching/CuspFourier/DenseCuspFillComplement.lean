import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspConnectedCore
import Papers.WP.Proof.Geometry.ActualCuspClassAreaBoundary
import Papers.WP.Proof.Geometry.ActualFiniteCuspPushIn

/-! Filling compact exterior components of an actual precompact smooth domain
preserves its native smooth boundary and cannot increase its perimeter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Local.ConformalWitness.AnchoredHull

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "Q" => OrbitSurface Γ
local notation "π" => OrbitSurface.projection Γ

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem original_smooth_domain_exterior (D : Set Q) (hD : IsOpen D)
    (hSmooth : HasNativeSmoothBoundary Γ D) :
    HasNativeSmoothBoundary Γ (closure D)ᶜ ∧ closure ((closure D)ᶜ) = Dᶜ := by
  let E := (closure D)ᶜ
  have hChart (z : ℍ) (hz : π z ∈ frontier D) :
      ∃ (W : Set ℂ) (g : ℂ → ℝ), IsOpen W ∧ (z : ℂ) ∈ W ∧
        ContDiffOn ℝ (⊤ : ENat) g W ∧ g (z : ℂ) = 0 ∧ fderiv ℝ g (z : ℂ) ≠ 0 ∧
        ∀ w : ℍ, (w : ℂ) ∈ W →
          (π w ∈ E ↔ g (w : ℂ) < 0) ∧ (π w ∈ closure E ↔ g (w : ℂ) ≤ 0) := by
    obtain ⟨W, g, hW, hzW, hg, hzero, hnz, hsign⟩ := hSmooth z hz
    have hDiff : ContDiffAt ℝ 1 g (z : ℂ) :=
      (hg.contDiffAt (hW.mem_nhds hzW)).of_le (by norm_num)
    obtain ⟨e, hze, hFirst, _⟩ := exists_real_regular_level_chart g z hDiff hnz
    let U : Set ℍ := UpperHalfPlane.coe ⁻¹' (W ∩ e.source)
    have hU : IsOpen U := (hW.inter e.open_source).preimage UpperHalfPlane.continuous_coe
    let p : U → Q := π ∘ Subtype.val
    let a (w : U) : ℂ := (w.val : ℂ)
    let b : U → ℝ := Prod.fst ∘ e ∘ a
    have hpCont : Continuous p := (OrbitSurface.continuous_projection Γ).comp continuous_subtype_val
    have hpOpen : IsOpenMap p :=
      (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.comp hU.isOpenMap_subtype_val
    have haCont : Continuous a := UpperHalfPlane.continuous_coe.comp continuous_subtype_val
    have haOpen : IsOpenMap a :=
      UpperHalfPlane.isOpenEmbedding_coe.isOpenMap.comp hU.isOpenMap_subtype_val
    have hbCont : Continuous b := continuous_fst.comp
      (e.continuousOn.comp_continuous haCont (fun w => w.property.2))
    have hbOpen : IsOpenMap b := isOpenMap_fst.comp (fun S hS => by
      rw [Set.image_comp]
      exact e.isOpen_image_of_subset_source (haOpen S hS) (by
        rintro _ ⟨w, _, rfl⟩
        exact w.property.2))
    have hb (w : U) : b w = g (w.val : ℂ) := hFirst _
    have hpos : p ⁻¹' D = b ⁻¹' Ioi (0 : ℝ) := by
      ext w
      simp only [mem_preimage, mem_Ioi, hb]
      exact hsign w.val w.property.1
    have hcl : p ⁻¹' closure D = b ⁻¹' Ici (0 : ℝ) := by
      rw [hpOpen.preimage_closure_eq_closure_preimage hpCont, hpos,
        ← hbOpen.preimage_closure_eq_closure_preimage hbCont, closure_Ioi]
    have hneg : p ⁻¹' E = b ⁻¹' Iio (0 : ℝ) := by
      rw [show E = (closure D)ᶜ from rfl, preimage_compl, hcl, ← preimage_compl, compl_Ici]
    have hnegcl : p ⁻¹' closure E = b ⁻¹' Iic (0 : ℝ) := by
      rw [hpOpen.preimage_closure_eq_closure_preimage hpCont, hneg,
        ← hbOpen.preimage_closure_eq_closure_preimage hbCont, closure_Iio]
    refine ⟨W ∩ e.source, g, hW.inter e.open_source, ⟨hzW, hze⟩,
      hg.mono inter_subset_left, hzero, hnz, ?_⟩
    intro w hw
    let y : U := ⟨w, hw⟩
    constructor
    · change (y ∈ p ⁻¹' E) ↔ g (w : ℂ) < 0
      rw [hneg]
      exact Iff.of_eq (congrArg (fun t : ℝ => t < 0) (hb y))
    · change (y ∈ p ⁻¹' closure E) ↔ g (w : ℂ) ≤ 0
      rw [hnegcl]
      exact Iff.of_eq (congrArg (fun t : ℝ => t ≤ 0) (hb y))
  constructor
  · intro z hz
    have hz' : π z ∈ frontier D := by
      change π z ∈ frontier ((closure D)ᶜ) at hz
      rw [frontier_compl] at hz
      exact frontier_closure_subset hz
    obtain ⟨W, g, hW, hzW, hg, hzero, hnz, hsign⟩ := hChart z hz'
    refine ⟨W, -g, hW, hzW, hg.neg, ?_, ?_, ?_⟩
    · simp [hzero]
    · simpa only [fderiv_neg, neg_ne_zero] using hnz
    · intro w hw
      simpa only [Pi.neg_apply, Left.neg_pos_iff] using (hsign w hw).1
  · refine Subset.antisymm (closure_minimal ?_ hD.isClosed_compl) ?_
    · exact compl_subset_compl.mpr subset_closure
    · intro q hq
      by_cases hqcl : q ∈ closure D
      · obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
        have hz : π z ∈ frontier D := hD.frontier_eq ▸ ⟨hqcl, hq⟩
        obtain ⟨W, g, _, hzW, _, hzero, _, hsign⟩ := hChart z hz
        exact (hsign z hzW).2.mpr (hzero.le)
      · exact subset_closure hqcl

private theorem open_component_frontier_subset {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {E : Set X} (hE : IsOpen E) {a : X} (ha : a ∈ E) :
    frontier (connectedComponentIn E a) ⊆ frontier E := by
  let V := connectedComponentIn E a
  have hV : IsOpen V := hE.connectedComponentIn
  have hVE : V ⊆ E := connectedComponentIn_subset _ _
  intro q hq
  change q ∈ frontier V at hq
  rw [hV.frontier_eq] at hq
  rw [hE.frontier_eq]
  refine ⟨closure_mono hVE hq.1, fun hqE => hq.2 ?_⟩
  have hpc : IsPreconnected (insert q V) :=
    isPreconnected_connectedComponentIn.subset_closure
      (subset_insert _ _) (insert_subset hq.1 subset_closure)
  exact hpc.subset_connectedComponentIn
    (subset_insert _ _ (mem_connectedComponentIn ha)) (insert_subset hqE hVE)
    (mem_insert _ _)

omit [IsCancelSMul Γ ℍ] in
/-- Fill any finite collection of actual compact complementary components
of a connected smooth domain together with their attaching frontiers.
Every genuine closed noncompact connected end in the exterior remains
disjoint from the resulting closure. -/
theorem actual_fill_compact_exterior_components (D : Set Q) (hD : IsOpen D)
    (hConn : IsConnected D) (hK : IsCompact (closure D))
    (hSmooth : HasNativeSmoothBoundary Γ D) (s : Finset Q)
    (hs : ∀ a ∈ s, a ∈ (closure D)ᶜ)
    (hCompact : ∀ a ∈ s, IsCompact (closure (connectedComponentIn (closure D)ᶜ a))) :
    let U := D ∪ ⋃ a ∈ s, closure (connectedComponentIn (closure D)ᶜ a)
    IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧ HasNativeSmoothBoundary Γ U ∧
      D ⊆ U ∧ frontier U ⊆ frontier D ∧
      ∀ T : Set Q, IsClosed T → IsConnected T → ¬ IsCompact T →
        T ⊆ (closure D)ᶜ → Disjoint (closure U) T := by
  classical
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace Q :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let : PathConnectedSpace ℍ := planeCoordinates.symm.pathConnectedSpace
  let : PathConnectedSpace Q :=
    (OrbitSurface.projection_surjective Γ).pathConnectedSpace (OrbitSurface.continuous_projection Γ)
  let E := (closure D)ᶜ
  let V (a : Q) := connectedComponentIn E a
  let F := ⋃ a ∈ s, closure (V a)
  let U := D ∪ F
  have hE : IsOpen E := isClosed_closure.isOpen_compl
  have hV (a : Q) : IsOpen (V a) := hE.connectedComponentIn
  have hVE (a : Q) : V a ⊆ E := connectedComponentIn_subset _ _
  have hF : IsCompact F := s.isCompact_biUnion hCompact
  have hSub : D ⊆ U := subset_union_left
  have hClosure : closure U = closure D ∪ F := by
    rw [show U = D ∪ F from rfl, closure_union, hF.isClosed.closure_eq]
  obtain ⟨hSmoothE, hClosureE⟩ := original_smooth_domain_exterior Γ D hD hSmooth
  have hFrontE : frontier E ⊆ frontier D := by
    rw [show E = (closure D)ᶜ from rfl, frontier_compl]
    exact frontier_closure_subset
  have hFrontV (a : Q) (ha : a ∈ s) : frontier (V a) ⊆ frontier E :=
    open_component_frontier_subset hE (hs a ha)
  have hOpen : IsOpen U := isOpen_iff_mem_nhds.mpr fun q hq => by
    rcases hq with hqD | hqF
    · exact Filter.mem_of_superset (hD.mem_nhds hqD) hSub
    · obtain ⟨a, ha, hqV⟩ := mem_iUnion₂.mp hqF
      have hIn : closure (V a) ⊆ U := fun y hy => Or.inr (mem_iUnion₂.mpr ⟨a, ha, hy⟩)
      by_cases hq' : q ∈ V a
      · exact Filter.mem_of_superset ((hV a).mem_nhds hq') (subset_closure.trans hIn)
      have hqFront : q ∈ frontier E := hFrontV a ha ((hV a).frontier_eq ▸ ⟨hqV, hq'⟩)
      obtain ⟨N, hN, _, hpc⟩ :=
        actual_smooth_domain_preconnected_boundary_slices Γ E hSmoothE q hqFront univ univ_mem
      obtain ⟨W, hWN, hW, hqW⟩ := mem_nhds_iff.mp hN
      obtain ⟨w, hwW, hwV⟩ := mem_closure_iff_nhds.mp hqV W (hW.mem_nhds hqW)
      have hLocal : E ∩ N ⊆ V a := by
        change E ∩ N ⊆ connectedComponentIn E a
        rw [connectedComponentIn_eq hwV]
        exact hpc.subset_connectedComponentIn ⟨hVE a hwV, hWN hwW⟩ inter_subset_left
      refine Filter.mem_of_superset (hW.mem_nhds hqW) (fun y hy => ?_)
      by_cases hyD : y ∈ D
      · exact hSub hyD
      apply hIn
      have hyE : y ∈ closure E := hClosureE.symm ▸ hyD
      apply closure_mono (show E ∩ W ⊆ V a from fun p hp => hLocal ⟨hp.1, hWN hp.2⟩)
      exact mem_closure_iff_nhds.mpr fun S hS => by
        obtain ⟨p, hp, hpE⟩ :=
          mem_closure_iff_nhds.mp hyE (S ∩ W) (inter_mem hS (hW.mem_nhds hy))
        exact ⟨p, hp.1, hpE, hp.2⟩
  have hFront : frontier U ⊆ frontier D := by
    intro q hq
    rw [hOpen.frontier_eq, hClosure] at hq
    rw [hD.frontier_eq]
    exact ⟨hq.1.resolve_right (fun hf => hq.2 (Or.inr hf)), fun hd => hq.2 (hSub hd)⟩
  have hOpenSmooth : HasNativeSmoothBoundary Γ U := by
    intro z hz
    have hzF : π z ∉ F := fun hf => ((hOpen.frontier_eq ▸ hz).2 : π z ∉ U) (Or.inr hf)
    obtain ⟨W, g, hW, hzW, hg, hzero, hNZ, hsign⟩ := hSmooth z (hFront hz)
    let p : ℂ → Q := π ∘ UpperHalfPlane.ofComplex
    have hp : ContinuousAt p (z : ℂ) := (OrbitSurface.continuous_projection Γ).continuousAt.comp
      (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ)) z.im_pos).continuousAt
    have hN : p ⁻¹' Fᶜ ∈ 𝓝 (z : ℂ) := hp.preimage_mem_nhds
      (hF.isClosed.isOpen_compl.mem_nhds (show p (z : ℂ) ∉ F by
        simpa only [p, Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hzF))
    obtain ⟨W', hW'F, hW', hzW'⟩ := mem_nhds_iff.mp hN
    refine ⟨W ∩ W', g, hW.inter hW', ⟨hzW, hzW'⟩, hg.mono inter_subset_left, hzero, hNZ, ?_⟩
    intro w hw
    have hwF : π w ∉ F := by
      have h : p (w : ℂ) ∉ F := hW'F hw.2
      simpa only [p, Function.comp_apply, UpperHalfPlane.ofComplex_apply] using h
    exact ⟨fun h => (hsign w hw.1).mp (h.resolve_right hwF), fun h => hSub ((hsign w hw.1).mpr h)⟩
  have hJoined (a : Q) (ha : a ∈ s) : IsPreconnected (D ∪ closure (V a)) := by
    have hNonempty := (isConnected_connectedComponentIn_iff.mpr (hs a ha)).nonempty
    have hProper : V a ≠ univ := by
      obtain ⟨y, hy⟩ := hConn.nonempty
      exact fun h => hVE a (h.symm ▸ mem_univ y) (subset_closure hy)
    obtain ⟨p, hp⟩ := nonempty_frontier_iff.mpr ⟨hNonempty, hProper⟩
    have hpD : p ∈ closure D := frontier_subset_closure (hFrontE (hFrontV a ha hp))
    have hpV : p ∈ closure (V a) := frontier_subset_closure hp
    have hD' := hConn.isPreconnected.subset_closure (subset_insert p D) (insert_subset hpD subset_closure)
    have he : insert p D ∪ closure (V a) = D ∪ closure (V a) := by
      rw [insert_union]
      exact insert_eq_of_mem (show p ∈ D ∪ closure (V a) from Or.inr hpV)
    exact he ▸ hD'.union p (mem_insert _ _) hpV isPreconnected_connectedComponentIn.closure
  have hConnU : IsConnected U := by
    refine ⟨hConn.nonempty.mono hSub, ?_⟩
    have he : U = ⋃ i : Option {a // a ∈ s}, (match i with
        | none => D
        | some a => D ∪ closure (V a.val)) := by
      ext y
      constructor
      · rintro (hyD | hyF)
        · exact mem_iUnion.mpr ⟨none, hyD⟩
        · obtain ⟨a, ha, hy⟩ := mem_iUnion₂.mp hyF
          exact mem_iUnion.mpr ⟨some ⟨a, ha⟩, Or.inr hy⟩
      · intro hy
        obtain ⟨i, hi⟩ := mem_iUnion.mp hy
        cases i with
        | none => exact hSub hi
        | some a =>
          exact hi.elim (fun h => hSub h) (fun h => Or.inr (mem_iUnion₂.mpr ⟨a.val, a.property, h⟩))
    rw [he]
    refine isPreconnected_iUnion (hConn.nonempty.mono fun y hy => mem_iInter.mpr ?_) ?_
    · rintro (_ | a)
      · exact hy
      · exact Or.inl hy
    · rintro (_ | a)
      · exact hConn.isPreconnected
      · exact hJoined a.val a.property
  refine ⟨hOpen, hConnU, hClosure.symm ▸ hK.union hF, hOpenSmooth, hSub, hFront, ?_⟩
  intro T hTclosed hTconn hTnoncompact hTE
  apply Set.disjoint_left.mpr
  intro q hq hqT
  rw [hClosure] at hq
  obtain hqD | hqF := hq
  · exact hTE hqT hqD
  obtain ⟨a, ha, hqV⟩ := mem_iUnion₂.mp hqF
  have hIn : q ∈ V a := by
    by_contra h
    have hfront : q ∈ frontier (V a) := (hV a).frontier_eq ▸ ⟨hqV, h⟩
    exact (hE.frontier_eq ▸ hFrontV a ha hfront).2 (hTE hqT)
  have hSubT : T ⊆ V a := by
    change T ⊆ connectedComponentIn E a
    rw [connectedComponentIn_eq hIn]
    exact hTconn.isPreconnected.subset_connectedComponentIn hqT hTE
  exact hTnoncompact ((hCompact a ha).of_isClosed_subset hTclosed (hSubT.trans subset_closure))

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

private theorem original_closed_cusp_connected_noncompact (δ : ℝ) (hδ : 0 < δ)
    (hquarter : δ < 1 / 4) (j : ParabolicCuspClass Γ) :
    IsConnected (closure (cuspClassRegionAt Γ δ j)) ∧
      ¬ IsCompact (closure (cuspClassRegionAt Γ δ j)) := by
  let a := cuspClassPrimitive Γ j
  let q := cuspClassShift Γ j
  let P := cuspClassFrame Γ j
  have hf := cuspClassFrame_form Γ j
  have hq := cuspClassShift_ne_zero Γ j
  rw [cuspClassRegionAt_representative]
  let H := cuspCutHeight q δ
  let e := actualClosedTailHomeomorph Γ a.val a.property P q hf hq δ hδ hquarter
  let : ConnectedSpace (Ici H) := isConnected_iff_connectedSpace.mp isConnected_Ici
  refine ⟨?_, ?_⟩
  · rw [← range_actualClosedTail Γ a.val P q hf hq δ hδ]
    exact isConnected_range (actualClosedTail Γ a.val P q hf δ).continuous
  · intro h
    let : CompactSpace (closure (cuspRegion Γ δ a.val)) := isCompact_iff_compactSpace.mp h
    let g (x : closure (cuspRegion Γ δ a.val)) : ℝ := (e.symm x).2.val
    have hg : Continuous g := continuous_subtype_val.comp (continuous_snd.comp e.symm.continuous)
    have hG : range g = Ici H := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (e.symm y).2.property
      · intro hx
        refine ⟨e (0, ⟨x, hx⟩), ?_⟩
        simp [g]
    obtain ⟨b, hb⟩ := (hG ▸ isCompact_range hg).bddAbove
    have hMax : max H b + 1 ∈ Ici H :=
      (le_max_left H b).trans (le_add_of_nonneg_right zero_le_one)
    have hb' : max H b + 1 ≤ b := hb hMax
    linarith [le_max_right H b]

/-- The actual finite fill stays precompact in the same truncated Dirichlet
core. In the original complete surface each deleted closed cusp is connected
and noncompact, so it cannot belong to a filled compact exterior component. -/
theorem actual_core_fill_compact_exterior (hArea : OrbitSurface.area Γ univ ≠ ⊤)
    (δ : ℝ) (hδ : 0 < δ) (hquarter : δ < 1 / 4)
    (D : Set Q) (hD : IsOpen D) (hConn : IsConnected D) (hK : IsCompact (closure D))
    (hSmooth : HasNativeSmoothBoundary Γ D)
    (hCore : closure D ⊆ interior (deepParabolicTruncation Γ δ))
    (s : Finset Q) (hs : ∀ a ∈ s, a ∈ (closure D)ᶜ)
    (hCompact : ∀ a ∈ s, IsCompact (closure (connectedComponentIn (closure D)ᶜ a))) :
    let U := D ∪ ⋃ a ∈ s, closure (connectedComponentIn (closure D)ᶜ a)
    IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧ HasNativeSmoothBoundary Γ U ∧
      closure U ⊆ interior (deepParabolicTruncation Γ δ) ∧
      D ⊆ U ∧ frontier U ⊆ frontier D ∧
      (Measure.hausdorffMeasure 1 (frontier U) : ℝ≥0∞) / OrbitSurface.area Γ U ≤
        Measure.hausdorffMeasure 1 (frontier D) / OrbitSurface.area Γ D := by
  obtain ⟨ho, hc, hk, hsm, hsub, hfront, hAvoid⟩ :=
    actual_fill_compact_exterior_components Γ D hD hConn hK hSmooth s hs hCompact
  let := finite_parabolicCuspClass Γ hArea
  have hInt : interior (deepParabolicTruncation Γ δ) =
      (⋃ j : ParabolicCuspClass Γ, closure (cuspClassRegionAt Γ δ j))ᶜ := by
    rw [deepParabolicTruncation, interior_compl, parabolicThinPart_eq_cuspClassRegions,
      closure_iUnion_of_finite]
  refine ⟨ho, hc, hk, hsm, ?_, hsub, hfront, ?_⟩
  · rw [hInt] at hCore ⊢
    intro x hx hxc
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxc
    obtain ⟨hConnected, hNoncompact⟩ := original_closed_cusp_connected_noncompact Γ δ hδ hquarter j
    have hOut : closure (cuspClassRegionAt Γ δ j) ⊆ (closure D)ᶜ :=
      fun q hq hqD => hCore hqD (mem_iUnion.mpr ⟨j, hq⟩)
    exact Set.disjoint_left.mp (hAvoid _ isClosed_closure hConnected hNoncompact hOut) hx hj
  · rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (measure_mono hfront) (ENNReal.inv_le_inv.mpr (measure_mono hsub))

omit [IsCancelSMul Γ ℍ] in
private theorem original_exterior_finite_seeds (D : Set Q) (hD : IsOpen D) (hne : D.Nonempty)
    (hK : IsCompact (closure D)) (hSmooth : HasNativeSmoothBoundary Γ D) :
    let E := (closure D)ᶜ
    ∃ s : Finset Q, (∀ a ∈ s, a ∈ E) ∧
      ∀ y ∈ E, ∃ a ∈ s, connectedComponentIn E y = connectedComponentIn E a := by
  classical
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace Q :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let : PathConnectedSpace ℍ := planeCoordinates.symm.pathConnectedSpace
  let : PathConnectedSpace Q :=
    (OrbitSurface.projection_surjective Γ).pathConnectedSpace (OrbitSurface.continuous_projection Γ)
  let E := (closure D)ᶜ
  have hE : IsOpen E := isClosed_closure.isOpen_compl
  have hFront : frontier E ⊆ frontier D := by
    rw [show E = (closure D)ᶜ from rfl, frontier_compl]
    exact frontier_closure_subset
  have hFrontCompact := hK.of_isClosed_subset isClosed_frontier
    (hFront.trans frontier_subset_closure)
  have hSmoothE := (original_smooth_domain_exterior Γ D hD hSmooth).1
  have hCharts (p : frontier E) : ∃ (W : Set Q) (a : Q),
      IsOpen W ∧ p.val ∈ W ∧ a ∈ E ∧ E ∩ W ⊆ connectedComponentIn E a := by
    obtain ⟨N, hN, _, hConn⟩ :=
      actual_smooth_domain_preconnected_boundary_slices Γ E hSmoothE p.val p.property univ univ_mem
    obtain ⟨W, hWN, hW, hpW⟩ := mem_nhds_iff.mp hN
    obtain ⟨a, haW, haE⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure p.property)
      W (hW.mem_nhds hpW)
    refine ⟨W, a, hW, hpW, haE, ?_⟩
    have h := hConn.subset_connectedComponentIn ⟨haE, hWN haW⟩ inter_subset_left
    exact fun b hb => h ⟨hb.1, hWN hb.2⟩
  choose W a hW hpW haE hLocal using hCharts
  obtain ⟨t, ht⟩ := hFrontCompact.elim_finite_subcover W hW
    (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hpW ⟨p, hp⟩⟩)
  refine ⟨t.image a, ?_, ?_⟩
  · intro b hb
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hb
    exact haE p
  · intro y hy
    let V := connectedComponentIn E y
    have hNon : V.Nonempty := ⟨y, mem_connectedComponentIn hy⟩
    have hProper : V ≠ univ := by
      obtain ⟨x, hx⟩ := hne
      intro h
      have hxV : x ∈ V := h.symm ▸ mem_univ x
      exact (connectedComponentIn_subset E y hxV) (subset_closure hx)
    obtain ⟨p, hp⟩ := nonempty_frontier_iff.mpr ⟨hNon, hProper⟩
    have hp' : p ∈ frontier E := open_component_frontier_subset hE hy hp
    obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.mp (ht hp')
    obtain ⟨w, hwW, hwV⟩ :=
      mem_closure_iff_nhds.mp (frontier_subset_closure hp) (W j) ((hW j).mem_nhds hpj)
    have hwE := connectedComponentIn_subset E y hwV
    have hwA := hLocal j ⟨hwE, hwW⟩
    exact ⟨a j, Finset.mem_image.mpr ⟨j, hj, rfl⟩,
      (connectedComponentIn_eq hwV).trans (connectedComponentIn_eq hwA).symm⟩

/-- Fill the closures of all actual compact complementary components before
straightening the remaining smooth domain. The result stays in the very
same compact Dirichlet core and has no larger physical perimeter to area
ratio. In particular every complementary disk and compact annulus has been
filled. All remaining exterior components are the same physical open
components as before and have noncompact closure. -/
theorem actual_core_remove_all_compact_exterior (hArea : OrbitSurface.area Γ univ ≠ ⊤)
    (δ : ℝ) (hδ : 0 < δ) (hquarter : δ < 1 / 4)
    (D : Set Q) (hD : IsOpen D) (hConn : IsConnected D) (hK : IsCompact (closure D))
    (hSmooth : HasNativeSmoothBoundary Γ D)
    (hCore : closure D ⊆ interior (deepParabolicTruncation Γ δ)) :
    ∃ U : Set Q, IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧ HasNativeSmoothBoundary Γ U ∧
      closure U ⊆ interior (deepParabolicTruncation Γ δ) ∧
      D ⊆ U ∧ frontier U ⊆ frontier D ∧
      (Measure.hausdorffMeasure 1 (frontier U) : ℝ≥0∞) / OrbitSurface.area Γ U ≤
        Measure.hausdorffMeasure 1 (frontier D) / OrbitSurface.area Γ D ∧
      ∀ x ∈ (closure U)ᶜ,
        connectedComponentIn (closure U)ᶜ x = connectedComponentIn (closure D)ᶜ x ∧
        ¬ IsCompact (closure (connectedComponentIn (closure U)ᶜ x)) := by
  classical
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace Q :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let E := (closure D)ᶜ
  let V (a : Q) := connectedComponentIn E a
  obtain ⟨s, hs, hCovers⟩ := original_exterior_finite_seeds Γ D hD hConn.nonempty hK hSmooth
  let t := s.filter (fun a => IsCompact (closure (V a)))
  have ht (a : Q) (ha : a ∈ t) : a ∈ E := hs a (Finset.mem_filter.mp ha).1
  have htK (a : Q) (ha : a ∈ t) : IsCompact (closure (V a)) := (Finset.mem_filter.mp ha).2
  let F := ⋃ a ∈ t, closure (V a)
  let U := D ∪ F
  have hClosure : closure U = closure D ∪ F := by
    rw [show U = D ∪ F from rfl, closure_union, (t.isCompact_biUnion htK).isClosed.closure_eq]
  obtain ⟨ho, hc, hk, hsm, hcore, hsub, hfront, hratio⟩ :=
    actual_core_fill_compact_exterior Γ hArea δ hδ hquarter D hD hConn hK hSmooth hCore t ht htK
  refine ⟨U, ho, hc, hk, hsm, hcore, hsub, hfront, hratio, ?_⟩
  have hOpenE : IsOpen E := isClosed_closure.isOpen_compl
  have hE : (closure U)ᶜ ⊆ E := compl_subset_compl.mpr (closure_mono hsub)
  intro x hx
  have hxE : x ∈ E := hE hx
  have hxF : x ∉ F := fun h => hx (hClosure.symm ▸ Or.inr h)
  have hVOut : V x ⊆ (closure U)ᶜ := by
    intro y hy hyU
    rw [hClosure] at hyU
    have hyE := connectedComponentIn_subset E x hy
    obtain hyD | hyF := hyU
    · exact hyE hyD
    obtain ⟨a, ha, hycl⟩ := mem_iUnion₂.mp hyF
    have hyVa : y ∈ V a := by
      by_contra h
      have hFront : y ∈ frontier (V a) := (hOpenE.connectedComponentIn.frontier_eq ▸ ⟨hycl, h⟩)
      exact (hOpenE.frontier_eq ▸ open_component_frontier_subset hOpenE (ht a ha) hFront).2 hyE
    have he : V x = V a := (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hyVa).symm
    have hxVa : x ∈ V a := he ▸ mem_connectedComponentIn hxE
    exact hxF (mem_iUnion₂.mpr ⟨a, ha, subset_closure hxVa⟩)
  have hEq : connectedComponentIn (closure U)ᶜ x = V x := by
    refine Subset.antisymm ?_ ?_
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx) ((connectedComponentIn_subset _ _).trans hE)
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hxE) hVOut
  refine ⟨hEq, ?_⟩
  rw [hEq]
  intro hkX
  obtain ⟨a, ha, hxa⟩ := hCovers x hxE
  have hxa' : V x = V a := hxa
  have hat : a ∈ t := Finset.mem_filter.mpr ⟨ha, hxa' ▸ hkX⟩
  have hxV : x ∈ V x := mem_connectedComponentIn hxE
  exact hxF (mem_iUnion₂.mpr ⟨a, hat, subset_closure (hxa' ▸ hxV)⟩)

/-- The precise Dirichlet perimeter infimum of Appendix R is unchanged
after removing every compact complementary component. All quantities are
on the same original truncated core of the original complete surface. -/
theorem original_core_dirichlet_cheeger_no_compact_exterior
    (hArea : OrbitSurface.area Γ univ ≠ ⊤) (δ : ℝ) (hδ : 0 < δ) (hquarter : δ < 1 / 4) :
    let M := deepParabolicTruncation Γ δ
    originalCoreDirichletCheeger Γ M =
      ⨅ (D : Set Q) (_ : (IsOpen D ∧ D.Nonempty ∧ closure D ⊆ interior M ∧
        HasNativeSmoothBoundary Γ D) ∧ IsConnected D ∧
        (∀ x ∈ (closure D)ᶜ, ¬ IsCompact (closure (connectedComponentIn (closure D)ᶜ x)))),
        (Measure.hausdorffMeasure 1 (frontier D) : ℝ≥0∞) / OrbitSurface.area Γ D := by
  let M := deepParabolicTruncation Γ δ
  have hM : IsCompact M := isCompact_deepParabolicTruncation Γ hArea δ hδ
  change originalCoreDirichletCheeger Γ M = _
  rw [original_core_dirichlet_cheeger_connected Γ M hM]
  apply le_antisymm
  · refine le_iInf fun D => le_iInf fun h => iInf_le_of_le D (iInf_le _ ⟨h.1, h.2.1⟩)
  · refine le_iInf fun D => le_iInf fun h => ?_
    have hK := hM.of_isClosed_subset isClosed_closure (h.1.2.2.1.trans interior_subset)
    obtain ⟨U, ho, hc, _, hm, hcore, _, _, hr, hComp⟩ :=
      actual_core_remove_all_compact_exterior Γ hArea δ hδ hquarter D
        h.1.1 h.2 hK h.1.2.2.2 h.1.2.2.1
    exact iInf_le_of_le U
      (iInf_le_of_le ⟨⟨ho, hc.nonempty, hcore, hm⟩, hc, fun x hx => (hComp x hx).2⟩ hr)

end WP.V5.Stage1.DenseCuspZero
