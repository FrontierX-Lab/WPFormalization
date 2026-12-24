import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPhysicalSignedFrontier
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOldCurveLocalGraph

/-! Local physical equations of the undisturbed old interface. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Filter Metric _root_.Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Local.ConformalWitness.RootedGeodesics

variable (Gpiece : Subgroup SL(2, ℝ)) [DiscreteTopology Gpiece] [IsCancelSMul Gpiece ℍ]
  (Y : Set ℍ)

local notation "Xside" => Space Gpiece Y

/-- The old compact frontier is locally the image of one immersed
parametrization. This is simultaneous for either of the two ends of
a periodic old loop and every interior point of a proper old arc. -/
theorem old_frontier_locally_immersed_trace {D : Set Xside}
    (hD : SmoothRelativeCut Gpiece Y D) {x : Xside} (hxOld : x ∈ frontier D)
    (hxInternal : x ∈ relativeInterior Gpiece Y) :
    ∃ (p : ℝ → OrbitSurface Gpiece) (t : ℝ), p t = x.val ∧
      (∀ᶠ s in 𝓝 t, regularOrbitCurveAt Gpiece p s) ∧
      ∀ B : Set ℝ, B ∈ 𝓝 t → ∃ A : Set ℝ, A ∈ 𝓝 t ∧ A ⊆ B ∧
        ∀ᶠ y in 𝓝 x, y ∈ frontier D ↔ ∃ s ∈ A, p s = y.val := by
  obtain ⟨_, _, n, m, f, a, hf, ha, hff, haa, hfa, hFront⟩ := hD
  let Trace : Fin n ⊕ Fin m → Set Xside := Sum.elim (fun j => (f j).trace) (fun j => range (a j))
  have hTrace : frontier D = ⋃ j, Trace j := by
    rw [hFront]
    ext y
    constructor
    · rintro (h | h)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨Sum.inl j, hj⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨Sum.inr j, hj⟩
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      rcases j with j | j
      · exact Or.inl (mem_iUnion.mpr ⟨j, hj⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨j, hj⟩)
  have hTraceC (j : Fin n ⊕ Fin m) : IsCompact (Trace j) := by
    rcases j with j | j
    · exact isCompact_range (f j).map.continuous
    · exact isCompact_range (a j).continuous
  have hTraceDisj : Pairwise (fun i j => Disjoint (Trace i) (Trace j)) := by
    intro i j hij
    rcases i with i | i <;> rcases j with j | j
    · exact hff (fun h => hij (congrArg Sum.inl h))
    · exact hfa i j
    · exact (hfa j i).symm
    · exact haa (fun h => hij (congrArg Sum.inr h))
  obtain ⟨j, hxJ⟩ := mem_iUnion.mp (hTrace ▸ hxOld)
  have hNearTrace := finite_compact_traces_locally_one hTraceC hTraceDisj hxJ
  rw [← hTrace] at hNearTrace
  rcases j with j | j
  · change x ∈ range (f j).map at hxJ
    obtain ⟨t, rfl⟩ := hxJ
    obtain ⟨p, hPeriod, hp, hReg⟩ := (hf j).2.1
    have hpC : Continuous p := by
      apply continuous_iff_continuousAt.mpr
      intro s
      obtain ⟨v, hpv, hv, _⟩ := hReg s
      have hvC : ContinuousAt v s :=
        UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr hv.continuousAt
      exact ((OrbitSurface.continuous_projection Gpiece).continuousAt.comp hvC).congr hpv.symm
    have hpInj : InjOn p (Ico (0 : ℝ) 1) := by
      intro s hs u hu he
      let s' : unitInterval := ⟨s, hs.1, hs.2.le⟩
      let u' : unitInterval := ⟨u, hu.1, hu.2.le⟩
      have hEq : (f j).map s' = (f j).map u' :=
        Subtype.ext ((hp s').symm.trans (he.trans (hp u')))
      exact congrArg Subtype.val ((hf j).1 (show s' ∈ Ico 0 1 from hs)
        (show u' ∈ Ico 0 1 from hu) hEq)
    have hpRange : range p = Subtype.val '' (f j).trace := by
      ext y
      constructor
      · rintro ⟨s, rfl⟩
        let u := toIcoMod one_pos 0 s
        have hu : u ∈ Ico (0 : ℝ) 1 := toIcoMod_mem_Ico' one_pos s
        let u' : unitInterval := ⟨u, hu.1, hu.2.le⟩
        exact ⟨(f j).map u', mem_range_self u',
          (hp u').symm.trans (hPeriod.sub_zsmul_eq (toIcoDiv one_pos 0 s))⟩
      · rintro ⟨y, ⟨s, rfl⟩, rfl⟩
        exact ⟨s.val, hp s⟩
    have hImage (y : Xside) : y.val ∈ range p ↔ y ∈ (f j).trace := by
      rw [hpRange]
      constructor
      · rintro ⟨q, hq, hqy⟩
        exact Subtype.ext hqy ▸ hq
      · exact fun hy => mem_image_of_mem _ hy
    refine ⟨p, t.val, hp t, Eventually.of_forall hReg, ?_⟩
    intro B hB
    refine ⟨B, hB, subset_rfl, ?_⟩
    have hLocalP := periodic_trace_locally_parameter_neighborhood hpC hPeriod hpInj hB
    have hLocalP' : ∀ᶠ y in 𝓝 ((f j).map t), y.val ∈ range p ↔ y.val ∈ p '' B := by
      have hPre : {y : OrbitSurface Gpiece | y ∈ range p ↔ y ∈ p '' B} ∈ 𝓝 ((f j).map t).val := by
        rw [← hp t]
        exact hLocalP
      exact (continuous_subtype_val.continuousAt :
        ContinuousAt (Subtype.val : Xside → OrbitSurface Gpiece) ((f j).map t)) hPre
    filter_upwards [hNearTrace, hLocalP'] with y hy hPy
    exact hy.trans ((hImage y).symm.trans hPy)
  · change x ∈ range (a j) at hxJ
    obtain ⟨t, rfl⟩ := hxJ
    obtain ⟨p, hp, hReg, _, _⟩ := (ha j).2.2.2.2
    have ht : (t : ℝ) ∈ Ioo 0 1 := by
      have hInt := hxInternal
      constructor
      · apply lt_of_le_of_ne t.property.1
        intro e
        exact (ha j).2.1 (show a j 0 ∈ relativeInterior Gpiece Y from
          (show t = 0 from Subtype.ext e.symm) ▸ hInt)
      · apply lt_of_le_of_ne t.property.2
        intro e
        exact (ha j).2.2.1 (show a j 1 ∈ relativeInterior Gpiece Y from
          (show t = 1 from Subtype.ext e) ▸ hInt)
    have hRegNear : ∀ᶠ u in 𝓝 t.val, regularOrbitCurveAt Gpiece p u :=
      (show ∀ᶠ u in 𝓝 t.val, u ∈ Ioo (0 : ℝ) 1 from isOpen_Ioo.mem_nhds ht).mono
        fun u hu => hReg u ⟨hu.1.le, hu.2.le⟩
    refine ⟨p, t.val, hp t, hRegNear, ?_⟩
    intro B hB
    have hN := inter_mem hB (isOpen_Ioo.mem_nhds ht)
    obtain ⟨A, hA, hAo, hAt⟩ := _root_.mem_nhds_iff.mp hN
    refine ⟨A, hAo.mem_nhds hAt, hA.trans inter_subset_left, ?_⟩
    have hLoc := compact_trace_locally_parameter_neighborhood (a j).continuous (ha j).1
      (hAo.preimage (continuous_subtype_val : Continuous (Subtype.val : unitInterval → ℝ))) hAt
    filter_upwards [hNearTrace, hLoc] with y hy hAy
    rw [hy]
    change y ∈ range (a j) ↔ ∃ s ∈ A, p s = y.val
    rw [hAy]
    constructor
    · rintro ⟨s, hsA, rfl⟩
      exact ⟨s.val, hsA, hp s⟩
    · rintro ⟨s, hsA, hsy⟩
      have hs := (hA hsA).2
      let s' : unitInterval := ⟨s, hs.1.le, hs.2.le⟩
      exact ⟨s', hsA, Subtype.ext ((hp s').symm.trans hsy)⟩

/-- Every interior lift has an open sheet projecting injectively into
the original physical quotient. -/
theorem exists_physical_interior_lift_sheet {v : ℍ} (hv : v ∈ interior Y) :
    ∃ (U : Set ℍ) (hvU : v ∈ U) (φ : U → Xside),
      IsOpen U ∧ U ⊆ interior Y ∧ IsOpenEmbedding φ ∧
      ∀ w : U, (φ w).val = OrbitSurface.projection Gpiece w.val := by
  obtain ⟨r, hr, hIso⟩ := OrbitSurface.exists_ball_projection_isometry Gpiece v
  let U := ball v r ∩ interior Y
  let φ (w : U) : Xside := ⟨OrbitSurface.projection Gpiece w.val,
    ⟨w.val, interior_subset w.property.2, rfl⟩⟩
  have hU : IsOpen U := isOpen_ball.inter isOpen_interior
  have hCont : Continuous φ := ((OrbitSurface.continuous_projection Gpiece).comp
    continuous_subtype_val).subtype_mk _
  have hInj : Function.Injective φ := by
    intro w w' he
    have hp : (⟨w.val, w.property.1⟩ : ball v r) = ⟨w'.val, w'.property.1⟩ :=
      hIso.injective (congrArg Subtype.val he)
    exact Subtype.ext (congrArg (Subtype.val : ball v r → ℍ) hp)
  have hπ : IsOpenMap (OrbitSurface.projection Gpiece) := by
    intro S hS
    rw [Metric.isOpen_iff]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨ρ, hρ, hBall⟩ := Metric.isOpen_iff.mp hS w hw
    refine ⟨ρ, hρ, ?_⟩
    rw [← OrbitSurface.image_ball_projection Gpiece]
    exact image_mono hBall
  have hMap : IsOpenMap φ := by
    intro S hS
    have hSet : φ '' S = Subtype.val ⁻¹' ((OrbitSurface.projection Gpiece ∘ Subtype.val) '' S) := by
      ext w
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, hEq⟩
        exact ⟨a, ha, Subtype.ext hEq⟩
    rw [hSet]
    exact ((hπ.comp hU.isOpenEmbedding_subtypeVal.isOpenMap) S hS).preimage continuous_subtype_val
  exact ⟨U, ⟨mem_ball_self hr, hv⟩, φ, hU, inter_subset_right,
    IsOpenEmbedding.of_continuous_injective_isOpenMap hCont hInj hMap, fun _ => rfl⟩

/-- An undisturbed original loop or arc is one smooth graph in a physical
upstairs sheet. One of the two real coordinates supplies its parameter. -/
theorem old_frontier_upstairs_complex_graph
    (hY : Invariant Gpiece Y) {D : Set Xside} (hD : SmoothRelativeCut Gpiece Y D)
    {x : Xside} (hx : x ∈ frontier D) (hInt : x ∈ relativeInterior Gpiece Y) :
    ∃ (U : Set ℍ) (v : ℍ) (C : ℂ ≃L[ℝ] (ℝ × ℝ)) (g : ℝ → ℝ),
      IsOpen U ∧ v ∈ U ∧ U ⊆ interior Y ∧ OrbitSurface.projection Gpiece v = x.val ∧
      InjOn (OrbitSurface.projection Gpiece) U ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
      ∀ w ∈ U, OrbitSurface.projection Gpiece w ∈ Subtype.val '' frontier D ↔
        (C (w : ℂ)).2 = g ((C (w : ℂ)).1) := by
  obtain ⟨p, t, hpx, hReg, hOld⟩ := old_frontier_locally_immersed_trace Gpiece Y hD hx hInt
  obtain ⟨q, hq, hSmooth⟩ := regularOrbitCurve_smooth_lift_near Gpiece p t hReg
  have hqC : ContinuousAt q t :=
    UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr hSmooth.self_of_nhds.continuousAt
  have hImmersed := regularOrbitCurveAt_lift_deriv_ne_zero Gpiece p t hReg.self_of_nhds hq hqC
  obtain ⟨C, g, inv, hg, hInvC, hInvT, hFirst, hReverse⟩ :=
    immersed_complex_curve_smooth_graph (fun s => (q s : ℂ)) t hSmooth hImmersed
  have hqX : OrbitSurface.projection Gpiece (q t) = x.val := hq.eq_of_nhds.symm.trans hpx
  have hqInterior : q t ∈ interior Y := by
    rw [← preimage_interior Gpiece Y hY]
    change OrbitSurface.projection Gpiece (q t) ∈ interior (imageDomain Gpiece Y)
    rw [hqX]
    exact hInt
  obtain ⟨U, hqU, φ, hU, hInside, hφ, hφProj⟩ :=
    exists_physical_interior_lift_sheet Gpiece Y hqInterior
  let v : U := ⟨q t, hqU⟩
  have hva : φ v = x := Subtype.ext ((hφProj v).trans hqX)
  let d (s : ℝ) := (C (q s : ℂ)).1
  let r := d t
  let B := {s : ℝ | q s ∈ U ∧ p s = OrbitSurface.projection Gpiece (q s) ∧
    (C (q s : ℂ)).2 = g (d s)}
  have hqUL : ∀ᶠ s in 𝓝 t, q s ∈ U := hqC (hU.mem_nhds hqU)
  have hB : B ∈ 𝓝 t := hqUL.and (hq.and hFirst)
  obtain ⟨A, hA, hAB, hPA⟩ := hOld B hB
  have hPA' : ∀ᶠ w in 𝓝 v, φ w ∈ frontier D ↔ ∃ s ∈ A, p s = (φ w).val := by
    have hData : {y : Xside | y ∈ frontier D ↔ ∃ s ∈ A, p s = y.val} ∈ 𝓝 (φ v) := by
      rw [hva]
      exact hPA
    exact (hφ.continuous.continuousAt : ContinuousAt φ v) hData
  have hInvA : ∀ᶠ a in 𝓝 r, inv a ∈ A :=
    hInvC (by simpa only [hInvT] using hA)
  let b (w : U) := (C (w.val : ℂ)).1
  have hbC : Continuous b := continuous_fst.comp (C.continuous.comp
    (UpperHalfPlane.continuous_coe.comp continuous_subtype_val))
  have hb : ∀ᶠ w in 𝓝 v, inv (b w) ∈ A ∧ (C (q (inv (b w)) : ℂ)).1 = b w ∧
      (C (q (inv (b w)) : ℂ)).2 = g (b w) := by
    have hData : {a : ℝ | inv a ∈ A ∧ (C (q (inv a) : ℂ)).1 = a ∧
        (C (q (inv a) : ℂ)).2 = g a} ∈ 𝓝 (b v) :=
      hInvA.and hReverse
    exact (hbC.continuousAt : ContinuousAt b v) hData
  have hGerm : ∀ᶠ w in 𝓝 v, φ w ∈ frontier D ↔ (C (w.val : ℂ)).2 = g (b w) := by
    filter_upwards [hPA', hb] with w hPAw hbw
    constructor
    · intro hw
      obtain ⟨s, hs, hp⟩ := hPAw.mp hw
      have hs' := hAB hs
      let a : U := ⟨q s, hs'.1⟩
      have he : a = w := hφ.injective (Subtype.ext ((hφProj a).trans (hs'.2.1.symm.trans hp)))
      have he' : q s = w.val := congrArg Subtype.val he
      simpa only [b, d, he'] using hs'.2.2
    · intro hw
      obtain ⟨hA', ha, hv⟩ := hbw
      have hs := hAB hA'
      have heC : C (q (inv (b w)) : ℂ) = C (w.val : ℂ) := Prod.ext ha (hv.trans hw.symm)
      have he : q (inv (b w)) = w.val := UpperHalfPlane.ext (C.injective heC)
      exact hPAw.mpr ⟨inv (b w), hA', hs.2.1.trans
        ((congrArg (OrbitSurface.projection Gpiece) he).trans (hφProj w).symm)⟩
  obtain ⟨W, hWSub, hW, hvW⟩ := _root_.mem_nhds_iff.mp hGerm
  let V : Set ℍ := Subtype.val '' W
  have hVO : IsOpen V := hU.isOpenEmbedding_subtypeVal.isOpenMap _ hW
  have hπInj : InjOn (OrbitSurface.projection Gpiece) V := by
    rintro _ ⟨a, _, rfl⟩ _ ⟨c, _, rfl⟩ he
    exact congrArg Subtype.val (hφ.injective (Subtype.ext
      ((hφProj a).trans (he.trans (hφProj c).symm))))
  refine ⟨V, q t, C, g, hVO, ⟨v, hvW, rfl⟩, ?_, hqX, hπInj, hg, ?_⟩
  · rintro _ ⟨a, _, rfl⟩
    exact hInside a.property
  · rintro _ ⟨a, ha, rfl⟩
    rw [← hφProj a]
    have hMem : (φ a).val ∈ Subtype.val '' frontier D ↔ φ a ∈ frontier D := by
      constructor
      · rintro ⟨y, hy, he⟩
        exact Subtype.ext he ▸ hy
      · exact fun h => mem_image_of_mem _ h
    exact hMem.trans (hWSub ha)

private theorem graph_function_fderiv_ne_zero
    (C : ℂ ≃L[ℝ] (ℝ × ℝ)) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : ℂ) :
    fderiv ℝ (fun w : ℂ => (C w).2 - g ((C w).1)) z ≠ 0 := by
  let a (q : ℝ × ℝ) := q.2 - g q.1
  let v := a ∘ C
  let p := C z
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := contDiff_snd.sub (hg.comp contDiff_fst)
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := ha.comp C.contDiff
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have ha' : fderiv ℝ a p (0, 1) = 1 := by
    change fderiv ℝ ((Prod.snd : ℝ × ℝ → ℝ) - g ∘ Prod.fst) p (0, 1) = 1
    rw [(hsnd.sub ((hg.differentiable (by simp) p.1).hasFDerivAt.comp p hfst)).fderiv]
    simp
  have hCompose : v ∘ C.symm = a := funext fun q => by simp [v]
  have hC : C.symm p = z := C.symm_apply_apply z
  have hv' : DifferentiableAt ℝ v (C.symm p) := hv.differentiable (by simp) _
  intro hZero
  change fderiv ℝ v z = 0 at hZero
  have hEq := (hv'.hasFDerivAt.comp p C.symm.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [hCompose, hC, hZero, ContinuousLinearMap.zero_comp] at hEq
  rw [hEq] at ha'
  simp at ha'

/-- The original open side of a physical old curve has a smooth signed
local equation in an actual upper-half-plane sheet. -/
theorem smoothRelativeCut_old_signed_frontier
    (hY : Invariant Gpiece Y) {D : Set Xside} (hD : SmoothRelativeCut Gpiece Y D)
    {x : Xside} (hx : x ∈ frontier D) (hInt : x ∈ relativeInterior Gpiece Y) :
    PhysicalSignedFrontierNeighborhood Gpiece Y D x := by
  obtain ⟨U, v, C, g, hU, hvU, hInside, hProj, _, hg, hGraph⟩ :=
    old_frontier_upstairs_complex_graph Gpiece Y hY hD hx hInt
  obtain ⟨W, hvW, φ, hW, hWInside, hφ, hφProj⟩ :=
    exists_physical_interior_lift_sheet Gpiece Y (hInside hvU)
  let V := U ∩ W
  have hV : IsOpen V := hU.inter hW
  let j (u : V) : W := ⟨u.val, u.property.2⟩
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp j hW.isOpenEmbedding_subtypeVal hV.isOpenEmbedding_subtypeVal
  let axis (w : V) : ℝ × ℝ := C (w.val : ℂ)
  have hAxis : IsOpenEmbedding axis := C.toHomeomorph.isOpenEmbedding.comp
    (UpperHalfPlane.isOpenEmbedding_coe.comp hV.isOpenEmbedding_subtypeVal)
  let S := range axis
  let e : V ≃ₜ S := hAxis.1.toHomeomorph
  let r := (C (v : ℂ)).1
  have hAngle : (C (v : ℂ)).2 = g r :=
    (hGraph v hvU).mp ⟨x, hx, hProj.symm⟩
  let v₀ : V := ⟨v, hvU, hvW⟩
  have hP : (1 * r, g r) ∈ S := by
    refine ⟨v₀, ?_⟩
    exact Prod.ext (by dsimp [axis, r]; ring) hAngle
  obtain ⟨ρ, a, hρ, ha, ha0, haFormula, _, haGraph⟩ :=
    exists_aligned_signed_graph_coordinates hAxis.isOpen_range (by norm_num : (1 : ℝ) * 1 = 1)
      hg.contDiffAt hP
  let up (q : ℝ × ℝ) : ℍ := (e.symm (a q)).val
  let chart : ℝ × ℝ → Xside := φ ∘ j ∘ e.symm ∘ a
  have hUp : IsOpenEmbedding up :=
    hV.isOpenEmbedding_subtypeVal.comp (e.symm.isOpenEmbedding.comp ha)
  have hChart : IsOpenEmbedding chart :=
    hφ.comp (hj.comp (e.symm.isOpenEmbedding.comp ha))
  have hUpV (q : ℝ × ℝ) : up q ∈ V := (e.symm (a q)).property
  have hCoord (q : ℝ × ℝ) : C (up q : ℂ) = (a q).val :=
    congrArg Subtype.val (e.apply_symm_apply (a q))
  have hUp0 : up (0, 0) = v := by
    have hEq : e v₀ = ⟨(1 * r, g r), hP⟩ :=
      Subtype.ext (by
        change C (v : ℂ) = (1 * r, g r)
        exact Prod.ext (one_mul r).symm hAngle)
    change (e.symm (a (0, 0))).val = v
    rw [ha0, ← hEq, e.symm_apply_apply]
  have hπ (q : ℝ × ℝ) : (chart q).val = OrbitSurface.projection Gpiece (up q) :=
    hφProj (j (e.symm (a q)))
  have hRead (E : Set Xside) (q : ℝ × ℝ) :
      OrbitSurface.projection Gpiece (up q) ∈ Subtype.val '' E ↔ chart q ∈ E := by
    rw [← hπ q]
    constructor
    · rintro ⟨y, hy, he⟩
      exact Subtype.ext he ▸ hy
    · exact fun h => mem_image_of_mem _ h
  have hFront : frontier (chart ⁻¹' D) = {q | q.2 = (0 : ℝ)} := by
    rw [← hChart.isOpenMap.preimage_frontier_eq_frontier_preimage hChart.continuous]
    ext q
    change chart q ∈ frontier D ↔ q.2 = 0
    rw [← hRead (frontier D) q, hGraph (up q) (hUpV q).1, hCoord]
    simpa only [one_mul] using haGraph q
  have hReg : interior (closure (chart ⁻¹' D)) = chart ⁻¹' D := by
    rw [← hChart.isOpenMap.preimage_closure_eq_closure_preimage hChart.continuous,
      ← hChart.isOpenMap.preimage_interior_eq_interior_preimage hChart.continuous, hD.2.1]
  obtain ⟨above, hSide⟩ : ∃ above : Bool, chart ⁻¹' D = cornerSide above (fun _ => 0) := by
    rcases regularOpen_eq_one_side_of_graph (g := fun _ => 0) continuous_const
      (hD.1.preimage hChart.continuous) hReg hFront with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  let b (w : ℂ) := (C w).2 - g ((C w).1)
  let σ : ℝ := if above then 1 else -1
  let f (w : ℂ) := σ * b w
  have hσ : σ ≠ 0 := by dsimp [σ]; split <;> norm_num
  have hb : ContDiff ℝ (⊤ : ℕ∞) b :=
    (contDiff_snd.sub (hg.comp contDiff_fst)).comp C.contDiff
  have hbV (q : ℝ × ℝ) : b (up q : ℂ) = ρ * Real.arctan q.2 := by
    change (C (up q : ℂ)).2 - g ((C (up q : ℂ)).1) = _
    rw [hCoord, haFormula, one_mul]
    ring
  refine ⟨range up, v, f, hUp.isOpen_range, ?_, ⟨(0, 0), hUp0⟩, hProj, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact hInside (hUpV q).1
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ he
    exact congrArg up (hChart.injective (Subtype.ext ((hπ p).trans (he.trans (hπ q).symm))))
  · rintro _ ⟨q, rfl⟩
    refine ⟨contDiffAt_const.mul hb.contDiffAt, ?_, ?_, ?_⟩
    · rw [hRead D q]
      change 0 < σ * b (up q : ℂ) ↔ q ∈ chart ⁻¹' D
      rw [hSide, hbV]
      have hPos : 0 < Real.arctan q.2 ↔ 0 < q.2 := by
        simpa only [Real.arctan_zero] using (Real.arctan_lt_arctan_iff (x := 0) (y := q.2))
      have hNeg : Real.arctan q.2 < 0 ↔ q.2 < 0 := by
        simpa only [Real.arctan_zero] using (Real.arctan_lt_arctan_iff (x := q.2) (y := 0))
      cases above
      · change 0 < -1 * (ρ * Real.arctan q.2) ↔ q.2 < 0
        rw [neg_one_mul, neg_pos, ← hNeg]
        constructor
        · intro h
          by_contra h'
          exact (not_lt_of_ge (mul_nonneg hρ.le (le_of_not_gt h'))) h
        · exact mul_neg_of_pos_of_neg hρ
      · change 0 < 1 * (ρ * Real.arctan q.2) ↔ 0 < q.2
        rw [one_mul, mul_pos_iff_of_pos_left hρ, hPos]
    · rw [hRead (frontier D) q]
      rw [← hChart.isOpenMap.preimage_frontier_eq_frontier_preimage hChart.continuous] at hFront
      change σ * b (up q : ℂ) = 0 ↔ q ∈ chart ⁻¹' frontier D
      rw [hFront, hbV, mul_eq_zero, or_iff_right hσ, mul_eq_zero, or_iff_right hρ.ne']
      change Real.arctan q.2 = 0 ↔ q.2 = 0
      simpa only [Real.arctan_zero] using Real.arctan_injective.eq_iff (a := q.2) (b := 0)
    · intro _
      have hf' : fderiv ℝ f (up q : ℂ) = σ • fderiv ℝ b (up q : ℂ) :=
        (((hb.contDiffAt).differentiableAt (by simp)).hasFDerivAt.const_smul σ).fderiv
      rw [hf']
      exact smul_ne_zero hσ (graph_function_fderiv_ne_zero C hg (up q : ℂ))

end WP.Spectral.RelativeGeodesic
