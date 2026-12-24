import Papers.WP.Proof.Topology.ActualFiniteCutCanonicalRegion
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeConnectingAugmentedCut
import Papers.WP.Proof.Geometry.ConvexGeodesicBoundaryCrossing
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Periodic
import Papers.WP.Proof.Critical.ShortConfigurationIntrinsicSimpleLift
import Papers.WP.Proof.Critical.ShortConfigurationRecordingRegionIdentification
import Mathlib.Topology.Order.Compact

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.PrimitiveTransport WP.Critical.ShortConfiguration
open scoped UpperHalfPlane MatrixGroups Classical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortRegularNeighborhoodGeometry WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.Stage1.SourceLoops

/-- A distinct genuine geodesic can meet only finitely many cut walls in a
compact parameter interval, and it meets each one at most once. -/
private theorem competitor_cut_parameters_finite
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ))
    (a : ℝ → ℍ) (ha : Isometry a) {p : ℝ} (hp : a p ∉ upstairsCut Δ F)
    (s t : ℝ) :
    (Icc s t ∩ a ⁻¹' upstairsCut Δ F).Finite := by
  let K := a '' Icc s t
  let J := {L : Set ℍ | L ∈ liftLines Δ F ∧ (L ∩ K).Nonempty}
  have hJ : J.Finite := finite_lifts_meeting_compact Δ F K (isCompact_Icc.image ha.continuous)
  have hwall (L : Set ℍ) (hL : L ∈ J) : (a ⁻¹' L).Finite := by
    obtain ⟨⟨c, hc, γ, rfl⟩, _⟩ := hL
    let v := fun r : ℝ => (γ : SL(2, ℝ)) • (Classes.representative Δ c).axis r
    have hv : Isometry v := (isometry_smul ℍ (γ : SL(2, ℝ))).comp
      (Classes.representative Δ c).isometry
    have hrange : axisLift Δ c γ = range v := by
      ext x
      simp only [mem_axisLift, mem_range, v, Subgroup.smul_def]
    apply Set.Subsingleton.finite
    intro x hx y hy
    by_contra hxy
    have hx' : a x ∈ range v := hrange.subset hx
    have hy' : a y ∈ range v := hrange.subset hy
    have heq := ConvexDomain.line_range_eq_of_two_points a v ha hv
      (fun h => hxy (ha.injective h)) (mem_range_self x) (mem_range_self y) hx' hy'
    apply hp
    rw [upstairsCut_eq_union]
    exact mem_iUnion.mpr ⟨axisLift Δ c γ, mem_iUnion.mpr
      ⟨⟨c, hc, γ, rfl⟩, hrange.symm.subset (heq.subset (mem_range_self p))⟩⟩
  apply (hJ.biUnion hwall).subset
  rintro x ⟨hx, hcut⟩
  have hmem : a x ∈ upstairsCut Δ F := hcut
  rw [upstairsCut_eq_union] at hmem
  obtain ⟨L, hL⟩ := mem_iUnion.mp hmem
  obtain ⟨hLF, hxL⟩ := mem_iUnion.mp hL
  exact mem_iUnion.mpr ⟨L, mem_iUnion.mpr
    ⟨⟨hLF, a x, hxL, ⟨x, hx, rfl⟩⟩, hxL⟩⟩

/-- A simple competing geodesic that visits both the marked component and
its exterior has an embedded excursion of length less than one period.
The excursion's interior avoids the entire original multicurve and the
closed marked component. -/
theorem moving_edge_competitor_excursion
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (b : Classes.Primitive Δ)
    (hSimple : InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ b).axis)
      (Ico 0 (Classes.length Δ b)))
    (hVisit : (Classes.trace Δ b ∩ ambientComponentImage Δ F z).Nonempty)
    (hOutside : (Classes.trace Δ b ∩ (closure (ambientComponentImage Δ F z))ᶜ).Nonempty) :
    ∃ s t : ℝ, s < t ∧ t - s < Classes.length Δ b ∧
      InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ b).axis) (Icc s t) ∧
      OrbitSurface.projection Δ ((Classes.representative Δ b).axis s) ∈ frontier (ambientComponentImage Δ F z) ∧
      OrbitSurface.projection Δ ((Classes.representative Δ b).axis t) ∈ cutTrace Δ F ∧
      (∀ r ∈ Ioo s t, OrbitSurface.projection Δ ((Classes.representative Δ b).axis r) ∉
        cutTrace Δ F ∪ closure (ambientComponentImage Δ F z)) := by
  let U := ambientComponentImage Δ F z
  let bAxis := Classes.representative Δ b
  let L := Classes.length Δ b
  let f := OrbitSurface.projection Δ ∘ bAxis.axis
  have hL : 0 < L := Classes.length_pos Δ b
  have hPer : Function.Periodic f L := rawAxis_projected_periodic Δ bAxis
  have hf : Continuous f := (OrbitSurface.continuous_projection Δ).comp bAxis.isometry.continuous
  have hU : IsOpen U := ambientComponentImage_open Δ F z
  have hFront : frontier U ⊆ cutTrace Δ F := by
    rw [RegionCompletion.frontier_ambientComponentImage Δ F z hz hs hd]
    rintro _ ⟨x, hx, rfl⟩
    exact pieceDomain_frontier_subset_cut Δ F z hz hx
  have hFrontAvoid : Disjoint U (cutTrace Δ F) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ hp
    exact cutComponent_subset Δ F z hx hp
  obtain ⟨_, ⟨_, ⟨p, rfl⟩, rfl⟩, hp⟩ := hVisit
  obtain ⟨_, ⟨_, ⟨q, rfl⟩, rfl⟩, hq⟩ := hOutside
  change f p ∈ U at hp
  change f q ∉ closure U at hq
  have hpCut : bAxis.axis p ∉ upstairsCut Δ F := Set.disjoint_left.mp hFrontAvoid hp
  let u := toIcoMod hL p q
  have huI : u ∈ Ico p (p + L) := toIcoMod_mem_Ico hL p q
  have hfu : f u = f q := hPer.sub_zsmul_eq (toIcoDiv hL p q)
  have hu : f u ∉ closure U := by rwa [hfu]
  have hpu : p < u := lt_of_le_of_ne huI.1 fun e => hu (e ▸ subset_closure hp)
  have hpEnd : f (p + L) ∈ U := by rwa [hPer p]
  have hit {a d : ℝ} (ha : a ∈ Icc a d) (he : d ∈ Icc a d)
      (hMeet : (f '' Icc a d ∩ U).Nonempty)
      (hOut : f a ∉ U ∨ f d ∉ U) : ∃ r ∈ Icc a d, f r ∈ cutTrace Δ F := by
    by_contra hNone
    have hAvoid : Disjoint (f '' Icc a d) (frontier U) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨r, hr, rfl⟩ hfFront
      exact hNone ⟨r, hr, hFront hfFront⟩
    have hSub := preconnected_subset_open_of_frontier_avoid U (f '' Icc a d) hU
      (isPreconnected_Icc.image f hf.continuousOn) hAvoid hMeet
    rcases hOut with hn | hn
    · exact hn (hSub ⟨a, ha, rfl⟩)
    · exact hn (hSub ⟨d, he, rfl⟩)
  let E := Icc p u ∩ f ⁻¹' closure U
  have hE : IsCompact E := isCompact_Icc.inter_right (isClosed_closure.preimage hf)
  have hEn : E.Nonempty := ⟨p, ⟨le_rfl, hpu.le⟩, subset_closure hp⟩
  obtain ⟨s, hsE, hsMax⟩ := hE.exists_isGreatest hEn
  have hsu : s < u := lt_of_le_of_ne hsE.1.2 fun e => hu (e ▸ hsE.2)
  have hFirstOutside : ∀ r ∈ Ioc s u, f r ∉ closure U := by
    intro r hr hcl
    exact (not_le_of_gt hr.1) (hsMax ⟨⟨hsE.1.1.trans hr.1.le, hr.2⟩, hcl⟩)
  have hsFront : f s ∈ frontier U := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨hsE.2, ?_⟩
    have hsCl : s ∈ closure (Ioo s u) := by
      rw [closure_Ioo hsu.ne]
      exact ⟨le_rfl, hsu.le⟩
    apply closure_mono (t := Uᶜ) ?_ (mem_closure_image hf.continuousAt hsCl)
    rintro _ ⟨r, hr, rfl⟩ h
    exact hFirstOutside r ⟨hr.1, hr.2.le⟩ (subset_closure h)
  let H := Ioc s (p + L) ∩ f ⁻¹' cutTrace Δ F
  have hH : H.Finite := by
    apply (competitor_cut_parameters_finite Δ F bAxis.axis bAxis.isometry hpCut p (p + L)).subset
    rintro r ⟨hr, hcut⟩
    exact ⟨⟨hsE.1.1.trans hr.1.le, hr.2⟩, hcut⟩
  have hHn : H.Nonempty := by
    obtain ⟨r, hr, hcut⟩ := hit ⟨le_rfl, huI.2.le⟩ ⟨huI.2.le, le_rfl⟩
      ⟨f (p + L), ⟨p + L, ⟨huI.2.le, le_rfl⟩, rfl⟩, hpEnd⟩
        (Or.inl fun h => hu (subset_closure h))
    exact ⟨r, ⟨hsu.trans_le hr.1, hr.2⟩, hcut⟩
  obtain ⟨t, htH, htMin⟩ := hH.isCompact.exists_isLeast hHn
  have hst : s < t := htH.1.1
  have htp : t < p + L := lt_of_le_of_ne htH.1.2 fun e =>
    (Set.disjoint_left.mp hFrontAvoid hpEnd) (e ▸ htH.2)
  have hNoCut : ∀ r ∈ Ioo s t, f r ∉ cutTrace Δ F := by
    intro r hr hrCut
    exact (not_le_of_gt hr.2) (htMin ⟨⟨hr.1, hr.2.le.trans htH.1.2⟩, hrCut⟩)
  obtain ⟨w, hsw, hw⟩ := exists_between (lt_min hst hsu)
  have hwt : w < t := hw.trans_le (min_le_left _ _)
  have hwOutside : f w ∉ closure U :=
    hFirstOutside w ⟨hsw, hw.le.trans (min_le_right _ _)⟩
  have hNoClosed : ∀ r ∈ Ioo s t, f r ∉ closure U := by
    intro r hr hcl
    have hrU : f r ∈ U := by
      by_contra h
      exact hNoCut r hr (hFront ⟨hcl, by simpa only [hU.interior_eq] using h⟩)
    have hSub := preconnected_subset_open_of_frontier_avoid U (f '' Ioo s t) hU
      (isPreconnected_Ioo.image f hf.continuousOn)
        (Set.disjoint_left.mpr (by
          rintro _ ⟨x, hx, rfl⟩ h
          exact hNoCut x hx (hFront h)))
        ⟨f r, ⟨r, hr, rfl⟩, hrU⟩
    exact hwOutside (subset_closure (hSub ⟨w, ⟨hsw, hwt⟩, rfl⟩))
  refine ⟨s, t, hst, by linarith [hsE.1.1], ?_, hsFront, htH.2, ?_⟩
  · have hI := periodic_injOn_ico_phase f L hL hPer hSimple p false
    intro x hx y hy he
    have hmem (v : ℝ) (hv : v ∈ Icc s t) : v - p ∈ Ico 0 L :=
      ⟨sub_nonneg.mpr (hsE.1.1.trans hv.1), (sub_lt_iff_lt_add).mpr (by
        simpa only [add_comm L p] using hv.2.trans_lt htp)⟩
    have hshift := hI (hmem x hx) (hmem y hy) (by
      simpa only [Bool.false_eq_true, ite_false, add_sub_cancel] using he)
    linarith
  · intro r hr h
    exact h.elim (hNoCut r hr) (hNoClosed r hr)

/-- The excursion's endpoints cannot lie on the same complete cut wall.
Two contacts would force the geodesic to lie on that wall even in its
interior, where it is in the genuine complement. -/
theorem competitor_excursion_distinct_cut_walls
    (Δ : Subgroup SL(2, ℝ)) (F : Finset (Classes.Primitive Δ))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hCut : ∀ r ∈ Ioo 0 ℓ, a r ∈ cutOpen Δ F) :
    ∀ L ∈ liftLines Δ F, a 0 ∈ L → a ℓ ∉ L := by
  rintro L ⟨c,hc,δ,rfl⟩ h₀ h₁
  let v := fun t : ℝ => (δ : SL(2, ℝ)) • (Classes.representative Δ c).axis t
  have hv : Isometry v := (isometry_smul ℍ (δ : SL(2, ℝ))).comp
    (Classes.representative Δ c).isometry
  have hRange : axisLift Δ c δ = range v := by
    ext x
    simp only [mem_axisLift, mem_range, v, Subgroup.smul_def]
  have he := ConvexDomain.line_range_eq_of_two_points a v ha hv (ha.injective.ne hℓ.ne)
    (mem_range_self 0) (mem_range_self ℓ) (hRange.subset h₀) (hRange.subset h₁)
  have hMid : a (ℓ / 2) ∈ axisLift Δ c δ :=
    hRange.symm.subset (he.subset (mem_range_self (ℓ / 2)))
  apply hCut (ℓ / 2) ⟨half_pos hℓ,half_lt_self hℓ⟩
  rw [upstairsCut_eq_union]
  exact mem_iUnion.mpr ⟨axisLift Δ c δ, mem_iUnion.mpr ⟨⟨c,hc,δ,rfl⟩,hMid⟩⟩

universe u v

/-- The excursion of an actual crossing competitor can be thickened and
straightened on the original surface. The added cuffs form a single simple
cut with all of the original waists, including both named ends of a
connecting excursion. -/
theorem moving_edge_competitor_augmented_cut_with_exterior_arc
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface))
    (F : Finset (Classes.Primitive l.group))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (z : F → ℍ) (hz : ∀ c, z c ∈ cutOpen l.group F)
    (hWaist : ∀ c : F, frontier (ambientComponentImage l.group F (z c)) =
      Classes.trace l.group c.val)
    (c : F) (b : Classes.Primitive l.group)
    (hSimple : InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group b).axis)
      (Ico 0 (Classes.length l.group b)))
    (hVisit : (Classes.trace l.group b ∩ ambientComponentImage l.group F (z c)).Nonempty)
    (hOutside : (Classes.trace l.group b ∩ (closure (ambientComponentImage l.group F (z c)))ᶜ).Nonempty) :
    let e := primitiveEquiv B.surface hc B.curves l
    let O := F.map e.symm.toEmbedding
    let γ := e.symm c.val
    ∃ (d : F) (a : ℝ → ℍ) (ℓ : ℝ),
      0 < ℓ ∧ ℓ < Classes.length l.group b ∧ Isometry a ∧
      InjOn (OrbitSurface.projection l.group ∘ a) (Icc 0 ℓ) ∧
      OrbitSurface.projection l.group (a 0) ∈ Classes.trace l.group c.val ∧
      OrbitSurface.projection l.group (a ℓ) ∈ Classes.trace l.group d.val ∧
      (∀ t ∈ Ioo 0 ℓ, a t ∈ cutOpen l.group F) ∧
      (∀ t ∈ Ioo 0 ℓ, ∀ j : F, OrbitSurface.projection l.group (a t) ∉
        closure (ambientComponentImage l.group F (z j))) ∧
      ∃ (N : EmbeddedNetwork.{u,0} B.surface.Point) (D : NeighborhoodData N),
        let η := e.symm d.val
        N.support = B.curves.trace γ ∪ B.curves.trace η ∪ (B.surface.project ∘ a) '' Icc 0 ℓ ∧
        let J := essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics hc
          (sourceLoopStraightening B hc l)
        let W := J \ O
        γ ∈ J ∧ η ∈ J ∧ W.card ≤ (if c = d then 2 else 1) ∧
        (∑ f ∈ W, B.curves.length f) ≤
          (if c = d then B.curves.length γ else B.curves.length γ + B.curves.length η) + 2 * ℓ ∧
        (∀ f ∈ O ∪ W, SimpleTrace B f) ∧
        (∀ f ∈ O ∪ W, ∀ j ∈ O ∪ W, f ≠ j → Disjoint (B.curves.trace f) (B.curves.trace j)) := by
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group ℍ := source_lift_free B.surface l
  let π := OrbitSurface.projection l.group
  let A (d : F) := ambientComponentImage l.group F (z d)
  let bAxis := Classes.representative l.group b
  obtain ⟨s,t,hst,hL,hArc,hsFront,⟨d,hdF,htTrace⟩,hAvoid⟩ :=
    moving_edge_competitor_excursion l.group F (z c) (hz c) hs hd b hSimple hVisit hOutside
  let d₀ : F := ⟨d, hdF⟩
  let a := fun x : ℝ => bAxis.axis (x + s)
  let ℓ := t - s
  have ha : Isometry a := bAxis.isometry.comp (isometry_add_right s)
  have hℓ : 0 < ℓ := sub_pos.mpr hst
  have h₀ : π (a 0) ∈ Classes.trace l.group c.val := by
    rw [← hWaist c]
    simpa only [a, zero_add] using hsFront
  have h₁ : π (a ℓ) ∈ Classes.trace l.group d₀.val := by
    simpa only [a, ℓ, sub_add_cancel] using htTrace
  have hParam : ∀ x ∈ Ioo 0 ℓ, x + s ∈ Ioo s t := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hCut : ∀ x ∈ Ioo 0 ℓ, a x ∈ cutOpen l.group F := by
    intro x hx h
    exact hAvoid (x + s) (hParam x hx) (Or.inl h)
  have hAwayC : ∀ x ∈ Ioo 0 ℓ, π (a x) ∉ A c := by
    intro x hx h
    exact hAvoid (x + s) (hParam x hx) (Or.inr (subset_closure h))
  have hInj : InjOn (π ∘ a) (Icc 0 ℓ) := by
    intro x hx y hy he
    have h' (k : ℝ) (hk : k ∈ Icc 0 ℓ) : k+s ∈ Icc s t :=
      ⟨by linarith [hk.1], by linarith [hk.2]⟩
    exact add_right_cancel (hArc (h' x hx) (h' y hy) he)
  have hFront (j : F) (x : ℍ) (hx : π x ∈ Classes.trace l.group j.val) :
      ∃ δ : l.group, axisLift l.group j.val δ ⊆ frontier (pieceDomain l.group F (z j)) := by
    rw [← hWaist j, RegionCompletion.frontier_ambientComponentImage l.group F (z j) (hz j) hs hd] at hx
    obtain ⟨y, hy, hEq⟩ := hx
    have hTrace : π y ∈ Classes.trace l.group j.val := by
      rw [← hWaist j, RegionCompletion.frontier_ambientComponentImage l.group F (z j) (hz j) hs hd]
      exact ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hwy⟩ := hTrace
    obtain ⟨δ, hδ⟩ := (OrbitSurface.projection_eq_iff l.group w y).mp hwy
    exact ⟨δ, cut_lift_whole_frontier l.group F hs hd (z j) (hz j) j.val j.property δ y
      ⟨w, hw, hδ⟩ hy⟩
  have hAwayOther (d₀ : F) (hn : c ≠ d₀) : ∀ x ∈ Ioo 0 ℓ, π (a x) ∉ A d₀ := by
    have hcd : c.val ≠ d₀.val := fun eq => hn (Subtype.ext eq)
    intro x hx h
    have hSub := preconnected_subset_open_of_frontier_avoid (A d₀)
      ((π ∘ a) '' Ioo 0 ℓ) (ambientComponentImage_open l.group F (z d₀))
      (isPreconnected_Ioo.image _ ((OrbitSurface.continuous_projection l.group).comp ha.continuous).continuousOn)
      (Set.disjoint_left.mpr (by
        rintro _ ⟨y, hy, rfl⟩ hFrontD
        have hTrace : π (a y) ∈ Classes.trace l.group d₀.val := (hWaist d₀).subset hFrontD
        exact hCut y hy ⟨d₀.val, d₀.property, hTrace⟩))
      ⟨π (a x), ⟨x, hx, rfl⟩, h⟩
    have h0cl : (0 : ℝ) ∈ closure (Ioo 0 ℓ) := by
      rw [closure_Ioo hℓ.ne]
      exact ⟨le_rfl, hℓ.le⟩
    have hProjCl : π (a 0) ∈ closure (A d₀) :=
      closure_mono hSub (mem_closure_image
        ((OrbitSurface.continuous_projection l.group).comp ha.continuous).continuousAt h0cl)
    have h0front : π (a 0) ∈ frontier (A d₀) := by
      refine ⟨hProjCl, fun hu => ?_⟩
      obtain ⟨y, hy, hEq⟩ := interior_subset hu
      apply cutComponent_subset l.group F (z d₀) hy
      change OrbitSurface.projection l.group y ∈ cutTrace l.group F
      rw [hEq]
      exact ⟨c.val, c.property, h₀⟩
    exact Set.disjoint_left.mp (hd c.val c.property d₀.val d₀.property hcd) h₀
      ((hWaist d₀).subset h0front)

  have hAllClosed : ∀ x ∈ Ioo 0 ℓ, ∀ j : F, π (a x) ∉ closure (A j) := by
    intro x hx j hCl
    by_cases hj : j = c
    · subst j
      exact hAvoid (x+s) (hParam x hx) (Or.inr hCl)
    · have hFr : π (a x) ∈ frontier (A j) :=
        ⟨hCl,fun hI => hAwayOther j (Ne.symm hj) x hx (interior_subset hI)⟩
      exact hCut x hx ⟨j.val,j.property,(hWaist j).subset hFr⟩
  obtain ⟨δ, hδ⟩ := hFront c (a 0) h₀
  refine ⟨d₀, a, ℓ, hℓ, hL, ha, hInj, h₀, h₁, hCut, hAllClosed, ?_⟩
  by_cases heq : c = d₀
  · obtain ⟨N,D,hN,hOld,hCard,hLen,hAllSimple,hAllDis⟩ :=
      moving_edge_returning_augmented_cut B hc l F hs hd (z c) (hz c) c.val c.property δ hδ
        a ha ℓ hℓ hInj h₀ (by simpa only [heq] using h₁) hCut hAwayC
    refine ⟨N, D, ?_, hOld, ?_, ?_, ?_, hAllSimple, hAllDis⟩
    · simpa only [heq, union_self] using hN
    · simpa only [heq] using hOld
    · simpa only [ite_eq_left heq] using hCard
    · simpa only [ite_eq_left heq] using hLen
  · have hcd : c.val ≠ d₀.val := fun h => heq (Subtype.ext h)
    obtain ⟨ε, hε⟩ := hFront d₀ (a ℓ) h₁
    obtain ⟨N,D,hN,hOld,hNew,hCard,hLen,hAllSimple,hAllDis⟩ :=
      moving_edge_connecting_arc_augmented_cut B hc l F hs hd c.val d₀.val c.property d₀.property hcd
        (z c) (z d₀) (hz c) (hz d₀) δ ε hδ hε a ha ℓ hℓ hInj h₀ h₁ hCut
        (fun x hx h => h.elim (hAwayC x hx) (hAwayOther d₀ heq x hx))
    exact ⟨N, D, hN, hOld, hNew, by simpa only [ite_eq_right heq] using hCard,
      by simpa only [ite_eq_right heq] using hLen, hAllSimple, hAllDis⟩

/-- The original short augmented-cut estimate for a crossing competitor. -/
theorem moving_edge_competitor_augmented_cut
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface))
    (F : Finset (Classes.Primitive l.group))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (z : F → ℍ) (hz : ∀ c, z c ∈ cutOpen l.group F)
    (hWaist : ∀ c : F, frontier (ambientComponentImage l.group F (z c)) =
      Classes.trace l.group c.val)
    (c : F) (b : Classes.Primitive l.group)
    (hSimple : InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group b).axis)
      (Ico 0 (Classes.length l.group b)))
    (hVisit : (Classes.trace l.group b ∩ ambientComponentImage l.group F (z c)).Nonempty)
    (hOutside : (Classes.trace l.group b ∩ (closure (ambientComponentImage l.group F (z c)))ᶜ).Nonempty) :
    let e := primitiveEquiv B.surface hc B.curves l
    let O := F.map e.symm.toEmbedding
    let γ := e.symm c.val
    ∃ (d : F) (a : ℝ → ℍ) (ℓ : ℝ),
      0 < ℓ ∧ ℓ < Classes.length l.group b ∧ Isometry a ∧
      InjOn (OrbitSurface.projection l.group ∘ a) (Icc 0 ℓ) ∧
      OrbitSurface.projection l.group (a 0) ∈ Classes.trace l.group c.val ∧
      OrbitSurface.projection l.group (a ℓ) ∈ Classes.trace l.group d.val ∧
      (∀ t ∈ Ioo 0 ℓ, a t ∈ cutOpen l.group F) ∧
      ∃ (N : EmbeddedNetwork.{u,0} B.surface.Point) (D : NeighborhoodData N),
        let η := e.symm d.val
        N.support = B.curves.trace γ ∪ B.curves.trace η ∪ (B.surface.project ∘ a) '' Icc 0 ℓ ∧
        let J := essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics hc
          (sourceLoopStraightening B hc l)
        let W := J \ O
        γ ∈ J ∧ η ∈ J ∧ W.card ≤ (if c = d then 2 else 1) ∧
        (∑ f ∈ W, B.curves.length f) ≤
          (if c = d then B.curves.length γ else B.curves.length γ + B.curves.length η) + 2 * ℓ ∧
        (∀ f ∈ O ∪ W, SimpleTrace B f) ∧
        (∀ f ∈ O ∪ W, ∀ j ∈ O ∪ W, f ≠ j → Disjoint (B.curves.trace f) (B.curves.trace j)) := by
  obtain ⟨d,a,ℓ,hℓ,hL,ha,hInj,h₀,h₁,hCut,_,hAugment⟩ :=
    moving_edge_competitor_augmented_cut_with_exterior_arc B hc l F hs hd z hz hWaist
      c b hSimple hVisit hOutside
  exact ⟨d,a,ℓ,hℓ,hL,ha,hInj,h₀,h₁,hCut,hAugment⟩

end WP.V5.Stage1.LeafNeighborhood
