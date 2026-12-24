import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicMeridianCyclicSupport
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCyclicContactTransfer
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicReturnJordanCap
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothFermiGerm
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRailCrossingElimination
import Mathlib.Topology.Compactness.LocallyCompact

/-! A physical meridian with a transverse original contact has no
other projected contour branch in its local original sheet. -/

noncomputable section
set_option autoImplicit false
open Filter Function Metric Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "π" => OrbitSurface.projection Γ

/-- A sufficiently small open trace neighborhood around an actual
original point contains only points with times in its designated
literal local interval. -/
theorem exists_original_projected_trace_time_neighborhood
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (q : ℝ → ℍ) (hq : Continuous q)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (g : Γ) (hDeck : ∀ t, q (t+1) = g • q t) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (OrbitSurface Γ), IsOpen U ∧ π (q x) ∈ U ∧
      ∀ y ∈ U, y ∈ f.trace → ∃ t ∈ ball x ε, π (q t) = y := by
  let F := π ∘ q
  let I := Icc (x-1/2) (x+1/2)
  let D := I \ ball x ε
  let U := (F '' D)ᶜ
  have hF : Continuous F := (OrbitSurface.continuous_projection Γ).comp hq
  have hU : IsOpen U := ((isCompact_Icc.diff isOpen_ball).image hF).isClosed.isOpen_compl
  have hPer : Periodic F 1 := by
    intro t
    change π (q (t+1)) = π (q t)
    rw [hDeck,OrbitSurface.projection_smul]
  have hWhole : F '' I = f.trace := by
    rw [show I = Icc (x-1/2) ((x-1/2)+1) from congrArg (Icc (x-1/2)) (by ring)]
    rw [hPer.image_Icc zero_lt_one,original_lift_projected_trace_eq f q hProj g hDeck]
  have hX : π (q x) ∈ U := by
    rintro ⟨t,⟨ht,htAway⟩,he⟩
    have hShort : max t x < min t x + 1 := by
      rcases le_total t x with htX | hxT
      · rw [max_eq_right htX,min_eq_left htX]; linarith [ht.1]
      · rw [max_eq_left hxT,min_eq_right hxT]; linarith [ht.2]
    have hInj := (original_short_arc_projection_and_deck_disjointness f hf q hProj g hDeck hShort).1
    have hTx := hInj (show t∈Icc (min t x) (max t x) from ⟨min_le_left _ _,le_max_left _ _⟩)
      (show x∈Icc (min t x) (max t x) from ⟨min_le_right _ _,le_max_right _ _⟩) he
    exact htAway (hTx.symm ▸ mem_ball_self hε)
  refine ⟨U,hU,hX,?_⟩
  intro y hy hyF
  obtain ⟨t,ht,he⟩ := hWhole.symm ▸ hyF
  exact ⟨t,by_contra fun ht' => hy ⟨t,⟨ht,ht'⟩,he⟩,he⟩

/-- Transversality isolates a projected contact of the actual physical
meridian without assuming that the full projected line is embedded. -/
theorem actual_meridian_original_contact_is_isolated
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (q : ℝ → ℍ) (hq : Continuous q)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (g : Γ) (hDeck : ∀ t, q (t+1) = g • q t)
    (rail : ℝ → ℍ) (hRail : Continuous rail) (hInjRail : Injective rail)
    (normal : ℍ → ℝ) (r : ℝ) (hFlat : ∀ s, normal (rail s) = r)
    (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn π Ω)
    {x u : ℝ} (hFoot : q x = rail u) (hFootΩ : rail u ∈ Ω)
    (hSmooth : ContDiff ℝ ∞ (normal ∘ q)) (hTrans : deriv (normal ∘ q) x ≠ 0) :
    ∀ᶠ s in 𝓝 u, π (rail s) ∈ f.trace → s = u := by
  let α := normal ∘ q
  obtain ⟨inv,hAt,hLeft,_⟩ := exists_smooth_local_inverse_neighborhood
    (Eventually.of_forall fun t => hSmooth.contDiffAt (x := t)) hTrans
  have hNear : ∀ᶠ t in 𝓝 x, q t ∈ Ω ∧ inv (α t) = t := by
    have hQ : ∀ᶠ t in 𝓝 x, q t ∈ Ω := hq.continuousAt.eventually (hΩ.mem_nhds (hFoot.symm ▸ hFootΩ))
    exact hQ.and hLeft
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  obtain ⟨U,hU,hX,hTime⟩ := exists_original_projected_trace_time_neighborhood Γ f hf q hq hProj g hDeck x hε
  have hU' : π (rail u) ∈ U := hFoot ▸ hX
  have hProjected : ∀ᶠ t in 𝓝 u, π (rail t) ∈ U :=
    ((OrbitSurface.continuous_projection Γ).comp hRail).continuousAt.eventually (hU.mem_nhds hU')
  have hSheet : ∀ᶠ t in 𝓝 u, rail t ∈ Ω := hRail.continuousAt.eventually (hΩ.mem_nhds hFootΩ)
  filter_upwards [hProjected,hSheet] with s hs hS hsC
  obtain ⟨t,ht,hp⟩ := hTime (π (rail s)) hs hsC
  have hEq : q t = rail s := hInj (hBall ht).1 hS hp
  have hEqHeight : α t = α x := by
    change normal (q t) = normal (q x)
    rw [hEq,hFoot,hFlat,hFlat]
  have htX : t = x := ((hBall ht).2).symm.trans ((congrArg inv hEqHeight).trans hAt)
  exact hInjRail (hEq.symm.trans (htX ▸ hFoot))

/-- Select the support and remove the two transverse contacts in the actual smooth chart. -/
theorem exists_actual_periodic_meridian_deletion_in_charted_selected_sheet {C : Set ℍ}
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun y => (q y : ℂ)) t ≠ 0)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (g : Γ) (hDeck : ∀ t, q (t+1) = g • q t)
    (e : ℍ ≃ₜ ℂ) (hInv : ContDiff ℝ ∞ (fun x : ℂ => (e.symm x : ℂ)))
    (hFwd : ∀ z : ℍ, ContDiffAt ℝ ∞ (fun w : ℂ => e (UpperHalfPlane.ofComplex w)) (z : ℂ))
    (hCurve : ∀ p : ℝ → ℍ, ContDiff ℝ ∞ (fun x => (p x : ℂ)) → ContDiff ℝ ∞ (e ∘ p))
    (s : ℝ) {u v a b : ℝ}
    (huv : u < v) (hab : a < b) (hShort : b < a+1)
    (k : ℂ ≃ₜ ℍ) (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn π Ω)
    (hInside : π '' Ω ⊆ interior (imageDomain Γ C))
    (fixed : Set ℍ) (hFixed : Disjoint (π '' fixed) (π '' Ω))
    (select : ℝ → ℝ → Set ℍ → Prop) :
    let rail (r : ℝ) := e.symm ⟨s, r⟩
    let K := k '' closedBall (0 : ℂ) 1
    K ⊆ Ω →
    ((q a = rail u ∧ q b = rail v) ∨ (q a = rail v ∧ q b = rail u)) →
    frontier K = q '' Icc a b ∪ rail '' Icc u v →
    Disjoint (π '' interior K) f.trace →
    Disjoint (π '' (rail '' Ioo u v)) f.trace →
    (∀ t ∈ Ioo a b, (e (q t)).re ≠ s) →
    deriv (fun t => (e (q t)).re) a ≠ 0 → deriv (fun t => (e (q t)).re) b ≠ 0 →
    (∀ l r : ℝ, l < u → v < r → MapsTo rail (Icc l r) Ω →
      ∃ V : Set ℍ, IsOpen V ∧ K ⊆ V ∧ V ⊆ Ω ∧ select l r V) →
    ∃ (l r : ℝ) (V : Set ℍ) (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
      l < u ∧ v < r ∧ V ⊆ Ω ∧ select l r V ∧
      (∀ x, p x = M.coverLift (1,q x)) ∧ (∀ x, p (x+1) = g • p x) ∧
      ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ (∀ x, deriv (fun y => (p y : ℂ)) x ≠ 0) ∧
      InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧
      (∀ (t : unitInterval) z, z ∈ fixed → M.coverLift (t,z) = z) ∧
      (∀ (t : unitInterval) z, π z ∉ π '' V → M.coverLift (t,z) = z) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, π (q t) ∈ π '' (rail '' Icc l r) → π (q t) ∈ π '' V) ∧
      (Ico (0 : ℝ) 1 ∩ (π ∘ q) ⁻¹' (π '' (rail '' Icc l r))).ncard = 2 ∧
      Disjoint (Ico (0 : ℝ) 1) ((π ∘ p) ⁻¹' (π '' (rail '' Icc l r))) := by
  let W (r : ℝ) := e.symm ⟨s, r⟩
  let K := k '' closedBall (0 : ℂ) 1
  change K ⊆ Ω → _
  intro hK hFeet hFront hCapInt hOff hNo hDa hDb hSelect
  have hKClosed : IsClosed K := ((isCompact_closedBall _ _).image k.continuous).isClosed
  have hWΩ : MapsTo W (Icc u v) Ω := by
    intro t ht
    have htF : W t ∈ frontier K := hFront.symm ▸ Or.inr (mem_image_of_mem W ht)
    exact hK (hKClosed.frontier_subset htF)
  have hQΩ : MapsTo q (Icc a b) Ω := by
    intro t ht
    have htF : q t ∈ frontier K := hFront.symm ▸ Or.inl (mem_image_of_mem q ht)
    exact hK (hKClosed.frontier_subset htF)
  have hWκ (t : ℝ) : e (W t) = ⟨s,t⟩ := e.apply_symm_apply _
  have hW : Continuous W := by
    have hEq : W = e.symm ∘ (fun t : ℝ => (⟨s,t⟩ : ℂ)) := by
      funext t
      change W t = e.symm ⟨s,t⟩
      exact e.injective ((hWκ t).trans (e.apply_symm_apply _).symm)
    rw [hEq]
    exact e.symm.continuous.comp (Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const : Continuous (fun _ : ℝ => s)).prodMk continuous_id))
  have hWI : Injective W := fun x y h => by
    have h' := congrArg (fun z : ℍ => (e z).im) h
    simpa only [hWκ] using h'
  have hWLevel (t : ℝ) : (e (W t)).re = s := congrArg Complex.re (hWκ t)
  have hQ : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  have hNormal : ContDiff ℝ ∞ (fun t => (e (q t)).re) := Complex.reCLM.contDiff.comp
    (hCurve q hq)
  have hUL : ∀ᶠ t in 𝓝 u, π (W t) ∈ f.trace → t = u := by
    rcases hFeet with h | h
    · exact actual_meridian_original_contact_is_isolated Γ f hf q hQ hProj g hDeck W hW hWI
        (fun z => (e z).re) s hWLevel Ω hΩ hInj h.1 (hWΩ ⟨le_rfl,huv.le⟩) hNormal hDa
    · exact actual_meridian_original_contact_is_isolated Γ f hf q hQ hProj g hDeck W hW hWI
        (fun z => (e z).re) s hWLevel Ω hΩ hInj h.2 (hWΩ ⟨le_rfl,huv.le⟩) hNormal hDb
  have hUR : ∀ᶠ t in 𝓝 v, π (W t) ∈ f.trace → t = v := by
    rcases hFeet with h | h
    · exact actual_meridian_original_contact_is_isolated Γ f hf q hQ hProj g hDeck W hW hWI
        (fun z => (e z).re) s hWLevel Ω hΩ hInj h.2 (hWΩ ⟨huv.le,le_rfl⟩) hNormal hDb
    · exact actual_meridian_original_contact_is_isolated Γ f hf q hQ hProj g hDeck W hW hWI
        (fun z => (e z).re) s hWLevel Ω hΩ hInj h.1 (hWΩ ⟨huv.le,le_rfl⟩) hNormal hDa
  obtain ⟨ε,hε,hLeft⟩ := Metric.mem_nhds_iff.mp hUL
  obtain ⟨δ,hδ,hRight⟩ := Metric.mem_nhds_iff.mp hUR
  obtain ⟨l₀,r₀,hl₀,hr₀,hExt,_⟩ := exists_extended_bounded_meridian_in_open_sheet W hW Ω hΩ huv.le hWΩ
  let l := max l₀ (u-ε/2)
  let r := min r₀ (v+δ/2)
  have hlu : l < u := max_lt hl₀ (by linarith)
  have hvr : v < r := lt_min hr₀ (by linarith)
  have hlr := hlu.trans (huv.trans hvr)
  have hL : u-ε/2 ≤ l := le_max_right _ _
  have hR : r ≤ v+δ/2 := min_le_right _ _
  have hExtend : MapsTo W (Icc l r) Ω := fun _ ht => hExt
    ⟨le_trans (le_max_left _ _) ht.1,ht.2.trans (min_le_left _ _)⟩
  let clip (t : ℝ) := W (max l (min r t))
  have hClipId (t : ℝ) (ht : t ∈ Icc l r) : clip t = W t := by
    dsimp only [clip]
    rw [min_eq_right ht.2,max_eq_right ht.1]
  have hSmall : Icc u v ⊆ Icc l r := Icc_subset_Icc hlu.le hvr.le
  have hClipΩ (t : ℝ) : clip t ∈ Ω := hExtend ⟨le_max_left _ _,max_le hlr.le (min_le_left _ _)⟩
  have hRange : range clip = W '' Icc l r := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨max l (min r t),⟨le_max_left _ _,max_le hlr.le (min_le_left _ _)⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,hClipId t ht⟩
  have hSeam (z : ℍ) (hz : z ∈ Ω) (h : π z ∈ range (π ∘ clip)) : (e z).re = s := by
    obtain ⟨t,ht⟩ := h
    have he := hInj (hClipΩ t) hz ht
    change clip t = z at he
    rw [←he]
    exact hWLevel _
  have hEvents (t : ℝ) (ht : t ∈ Icc l r) (he : π (W t) ∈ f.trace) : t = u ∨ t = v := by
    rcases le_or_gt t u with h | h
    · left
      have hNear : t ∈ ball u ε := by
        rw [mem_ball,Real.dist_eq,abs_lt]
        exact ⟨by linarith [hL,ht.1],by linarith [h]⟩
      exact hLeft hNear he
    · rcases le_or_gt v t with h' | h'
      · right
        have hNear : t ∈ ball v δ := by
          rw [mem_ball,Real.dist_eq,abs_lt]
          exact ⟨by linarith [h'],by linarith [hR,ht.2]⟩
        exact hRight hNear he
      · exact False.elim (disjoint_left.mp hOff ⟨W t,⟨t,⟨h,h'⟩,rfl⟩,rfl⟩ he)
  let E := Ico (0 : ℝ) 1 ∩ (π ∘ q) ⁻¹' range (π ∘ clip)
  let Feet := ({π (W u),π (W v)} : Set (OrbitSurface Γ))
  have hEImg : (π ∘ q) '' E ⊆ Feet := by
    rintro _ ⟨t,ht,rfl⟩
    have htF : π (q t) ∈ f.trace := ⟨⟨t,Ico_subset_Icc_self ht.1⟩,(hProj ⟨t,Ico_subset_Icc_self ht.1⟩).symm⟩
    obtain ⟨x,hx⟩ := ht.2
    change π (clip x) = π (q t) at hx
    obtain ⟨y,hy,he⟩ := hRange.subset (mem_range_self x)
    have hqY : π (W y) = π (q t) := (congrArg π he).trans hx
    rcases hEvents y hy (hqY.symm ▸ htF) with h | h
    · exact Or.inl (h ▸ hqY.symm)
    · exact Or.inr (h ▸ hqY.symm)
  have hFeetFin : Feet.Finite := (finite_singleton _).insert _
  have hFinite : E.Finite := (hFeetFin.subset hEImg).of_finite_image (hSimple.mono inter_subset_left)
  have hClipFeet (t : ℝ) (ht : t ∈ Icc u v) : clip t = W t := hClipId t (hSmall ht)
  have hClipU := hClipFeet u ⟨le_rfl,huv.le⟩
  have hClipV := hClipFeet v ⟨huv.le,le_rfl⟩
  let D : OriginalFermiRailReturn Γ q clip u v :=
    { deck := 1, start := a, finish := b, ordered := hab, short := hShort
      feet := by simpa only [one_smul,hClipU,hClipV] using hFeet
      noInterveningHit := by
        intro t ht he
        rw [one_smul] at he
        exact hNo t ht (hSeam (q t) (hQΩ (Ioo_subset_Icc_self ht)) he) }
  have hB : frontier K = (fun t : ℝ => D.deck • q t) '' Icc D.start D.finish ∪ clip '' Icc u v := by
    have hRailEq : clip '' Icc u v = W '' Icc u v := image_congr hClipFeet
    simpa only [D,one_smul,hRailEq] using hFront
  have hOff' : Disjoint (Ioo u v) ((π ∘ clip) ⁻¹' f.trace) := by
    apply disjoint_left.mpr
    intro t ht hx
    have hxF : π (W t) ∈ f.trace := by
      change π (clip t) ∈ f.trace at hx
      rwa [hClipFeet t (Ioo_subset_Icc_self ht)] at hx
    exact disjoint_left.mp hOff ⟨W t,⟨t,ht,rfl⟩,rfl⟩ hxF
  obtain ⟨V,hV,hKV,hVΩ,hSelected⟩ := hSelect l r hlu hvr hExtend
  have hProjSubset : π '' V ⊆ π '' Ω := image_mono hVΩ
  have hSeam' (z : ℍ) (hz : z ∈ V) (h : π z ∈ range (π ∘ clip)) : (e z).re = s :=
    hSeam z (hVΩ hz) h
  let hold := fixed ∪ π ⁻¹' (π '' V)ᶜ
  have hHold : Disjoint (π '' hold) (π '' V) := by
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ hzΩ
    rcases hz with h | h
    · exact disjoint_left.mp hFixed (mem_image_of_mem π h) (hProjSubset hzΩ)
    · exact h hzΩ
  have hRailLine (x : ℝ) (hx : x ∈ Icc u v) : e (clip x) = ⟨s, x⟩ := by
    rw [hClipFeet x hx, hWκ]
  have hChordLine : segment ℝ (e (clip u)) (e (clip v)) ⊆ e '' (clip '' Icc u v) := by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    let w := AffineMap.lineMap u v t
    have hw : w ∈ Icc u v := (convex_Icc (𝕜 := ℝ) u v).segment_subset
      (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) (lineMap_mem_segment ℝ u v ht)
    refine ⟨clip w, ⟨w, hw, rfl⟩, ?_⟩
    rw [hRailLine w hw, hRailLine u (left_mem_Icc.mpr huv.le),
      hRailLine v (right_mem_Icc.mpr huv.le)]
    apply Complex.ext
    · simp [AffineMap.lineMap_apply_module, Complex.add_re, Complex.real_smul]
      ring
    · simp [w, AffineMap.lineMap_apply_module, Complex.add_im, Complex.real_smul]
  have hSurj : Surjective Complex.reCLM := fun x => ⟨⟨x, 0⟩, rfl⟩
  obtain ⟨M,p,hp,hpDeck,hpC,hpReg,hpSimple,hFixedP,_,hFinP,hDrop⟩ :=
    exists_actual_periodic_crossing_removal_of_clean_linear_cap_in_chart
      f hf q hq hReg hProj hSimple g hDeck e hInv hFwd hCurve clip Complex.reCLM hSurj
      huv k V hV (hInj.mono hVΩ) (hProjSubset.trans hInside) hold hHold
      (fun x => hWLevel (max l (min r x))) hChordLine hSeam' D hKV hB hCapInt hOff'
      (by simpa only [D, one_smul, Complex.reCLM_apply] using hNo) (by simpa only [D, one_smul, Complex.reCLM_apply] using hDa)
      (by simpa only [D, one_smul, Complex.reCLM_apply] using hDb) hFinite
  have hFeetNe : π (W u) ≠ π (W v) := fun h => huv.ne (hWI
    (hInj (hWΩ ⟨le_rfl,huv.le⟩) (hWΩ ⟨huv.le,le_rfl⟩) h))
  have hFeetCard : Feet.ncard = 2 := ncard_pair hFeetNe
  have hN : E.ncard ≤ 2 := by
    rw [← (hSimple.mono (show E⊆Ico (0 : ℝ) 1 from inter_subset_left)).ncard_image, ←hFeetCard]
    exact ncard_le_ncard hEImg hFeetFin
  have hCard : E.ncard = 2 := by change _ + 2 = E.ncard at hDrop; omega
  have hEmpty : (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' range (π ∘ clip)) = ∅ :=
    (ncard_eq_zero hFinP).mp (by change _ + 2 = E.ncard at hDrop; omega)
  have hClipProj : range (π ∘ clip) = π '' (W '' Icc l r) := by rw [range_comp,hRange]
  rw [hClipProj] at hEmpty
  have hCard' : (Ico (0 : ℝ) 1 ∩ (π ∘ q) ⁻¹' (π '' (W '' Icc l r))).ncard = 2 := by
    rw [← hClipProj]
    exact hCard
  have hOldWithin (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (hClip' : π (q t) ∈ π '' (W '' Icc l r)) :
      π (q t) ∈ π '' V := by
    have hE : t ∈ E := by
      refine ⟨ht,?_⟩
      change π (q t) ∈ range (π ∘ clip)
      rwa [hClipProj]
    have hFootK {w : ℝ} (hw : w ∈ Icc u v) : W w ∈ K := by
      have hf : W w ∈ frontier K := hFront.symm ▸ Or.inr (mem_image_of_mem W hw)
      exact hKClosed.frontier_subset hf
    have he : π (q t) ∈ Feet := hEImg (mem_image_of_mem (π ∘ q) hE)
    rcases he with h | h
    · exact h.symm ▸ mem_image_of_mem π (hKV (hFootK ⟨le_rfl,huv.le⟩))
    · exact h.symm ▸ mem_image_of_mem π (hKV (hFootK ⟨huv.le,le_rfl⟩))
  exact ⟨l,r,V,M,p,hlu,hvr,hVΩ,hSelected,hp,hpDeck,hpC,hpReg,hpSimple,fun t z hz => hFixedP t z (Or.inl hz),
    fun t z hz => hFixedP t z (Or.inr hz),hOldWithin,hCard',disjoint_iff_inter_eq_empty.mpr hEmpty⟩

/-- A clean-chart motion may shrink its actual open support after choosing
the two regular feet and the bounded meridian interval. -/
theorem exists_actual_periodic_meridian_deletion_of_charted_original_cap_in_selected_sheet {C : Set ℍ}
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun y => (q y : ℂ)) t ≠ 0)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (g : Γ) (hDeck : ∀ t, q (t+1) = g • q t)
    (frame : SL(2, ℝ)) (s : ℝ) {u v a b : ℝ}
    (huv : u < v) (hab : a < b) (hShort : b < a+1)
    (k : ℂ ≃ₜ ℍ) (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn π Ω)
    (hInside : π '' Ω ⊆ interior (imageDomain Γ C))
    (fixed : Set ℍ) (hFixed : Disjoint (π '' fixed) (π '' Ω))
    (select : ℝ → ℝ → Set ℍ → Prop) :
    let e := originalFermiSecantChart frame
    let rail (r : ℝ) := frame • WP.V5.Stage1.FermiCollar.fermiPoint r s
    let K := k '' closedBall (0 : ℂ) 1
    K ⊆ Ω →
    ((q a = rail u ∧ q b = rail v) ∨ (q a = rail v ∧ q b = rail u)) →
    frontier K = q '' Icc a b ∪ rail '' Icc u v →
    Disjoint (π '' interior K) f.trace →
    Disjoint (π '' (rail '' Ioo u v)) f.trace →
    (∀ t ∈ Ioo a b, (e (q t)).re ≠ s) →
    deriv (fun t => (e (q t)).re) a ≠ 0 → deriv (fun t => (e (q t)).re) b ≠ 0 →
    (∀ l r : ℝ, l < u → v < r → MapsTo rail (Icc l r) Ω →
      ∃ V : Set ℍ, IsOpen V ∧ K ⊆ V ∧ V ⊆ Ω ∧ select l r V) →
    ∃ (l r : ℝ) (V : Set ℍ) (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
      l < u ∧ v < r ∧ V ⊆ Ω ∧ select l r V ∧
      (∀ x, p x = M.coverLift (1,q x)) ∧ (∀ x, p (x+1) = g • p x) ∧
      ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ (∀ x, deriv (fun y => (p y : ℂ)) x ≠ 0) ∧
      InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧
      (∀ (t : unitInterval) z, z ∈ fixed → M.coverLift (t,z) = z) ∧
      (∀ (t : unitInterval) z, π z ∉ π '' V → M.coverLift (t,z) = z) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, π (q t) ∈ π '' (rail '' Icc l r) → π (q t) ∈ π '' V) ∧
      (Ico (0 : ℝ) 1 ∩ (π ∘ q) ⁻¹' (π '' (rail '' Icc l r))).ncard = 2 ∧
      Disjoint (Ico (0 : ℝ) 1) ((π ∘ p) ⁻¹' (π '' (rail '' Icc l r))) := by
  let e := originalFermiSecantChart frame
  have hPoint (t : ℝ) :
      e.symm ⟨s, t⟩ = frame • WP.V5.Stage1.FermiCollar.fermiPoint t s := by
    apply e.injective
    rw [e.apply_symm_apply, originalFermiSecantChart_point]
  simpa only [hPoint] using
    exists_actual_periodic_meridian_deletion_in_charted_selected_sheet Γ
      f hf q hq hReg hProj hSimple g hDeck e (originalFermiSecantChart_contDiff_inverse frame)
      (originalFermiSecantChart_contDiffAt_upper frame) (originalFermiSecantChart_contDiff_curve frame)
      s huv hab hShort k Ω hΩ hInj hInside fixed hFixed select


/-- The charted clean cap on the actual original lift removes its two
physical meridian crossings. Both ends of the meridian clip are selected
in the existing sheet, where transverse original contacts force finiteness. -/
theorem exists_actual_periodic_meridian_deletion_of_charted_original_cap {C : Set ℍ}
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun y => (q y : ℂ)) t ≠ 0)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (g : Γ) (hDeck : ∀ t, q (t+1) = g • q t)
    (frame : SL(2, ℝ)) (s : ℝ) {u v a b : ℝ}
    (huv : u < v) (hab : a < b) (hShort : b < a+1)
    (k : ℂ ≃ₜ ℍ) (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn π Ω)
    (hInside : π '' Ω ⊆ interior (imageDomain Γ C))
    (fixed : Set ℍ) (hFixed : Disjoint (π '' fixed) (π '' Ω)) :
    let e := originalFermiSecantChart frame
    let rail (r : ℝ) := frame • WP.V5.Stage1.FermiCollar.fermiPoint r s
    let K := k '' closedBall (0 : ℂ) 1
    K ⊆ Ω →
    ((q a = rail u ∧ q b = rail v) ∨ (q a = rail v ∧ q b = rail u)) →
    frontier K = q '' Icc a b ∪ rail '' Icc u v →
    Disjoint (π '' interior K) f.trace →
    Disjoint (π '' (rail '' Ioo u v)) f.trace →
    (∀ t ∈ Ioo a b, (e (q t)).re ≠ s) →
    deriv (fun t => (e (q t)).re) a ≠ 0 → deriv (fun t => (e (q t)).re) b ≠ 0 →
    ∃ (l r : ℝ) (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ), l < u ∧ v < r ∧
      (∀ x, p x = M.coverLift (1,q x)) ∧ (∀ x, p (x+1) = g • p x) ∧
      ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ (∀ x, deriv (fun y => (p y : ℂ)) x ≠ 0) ∧
      InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧
      (∀ (t : unitInterval) z, z ∈ fixed → M.coverLift (t,z) = z) ∧
      (∀ (t : unitInterval) z, π z ∉ π '' Ω → M.coverLift (t,z) = z) ∧
      (Ico (0 : ℝ) 1 ∩ (π ∘ q) ⁻¹' (π '' (rail '' Icc l r))).ncard = 2 ∧
      Disjoint (Ico (0 : ℝ) 1) ((π ∘ p) ⁻¹' (π '' (rail '' Icc l r))) := by
  let K := k '' closedBall (0 : ℂ) 1
  change K ⊆ Ω → _
  intro hK hFeet hFront hCapInt hOff hNo hDa hDb
  obtain ⟨l,r,V,M,p,hlu,hvr,hVΩ,_,hp,hpD,hpC,hpR,hpI,hFix,hOuter,_,hCount,hNoNew⟩ :=
    exists_actual_periodic_meridian_deletion_of_charted_original_cap_in_selected_sheet Γ
      f hf q hq hReg hProj hSimple g hDeck frame s huv hab hShort k Ω hΩ hInj hInside fixed hFixed
      (fun _ _ _ => True) hK hFeet hFront hCapInt hOff hNo hDa hDb (fun _ _ _ _ _ => ⟨Ω,hΩ,hK,Subset.rfl,trivial⟩)
  exact ⟨l,r,M,p,hlu,hvr,hp,hpD,hpC,hpR,hpI,hFix,
    fun t z hz => hOuter t z (fun h => hz (image_mono hVΩ h)),hCount,hNoNew⟩

/-- Delete two physical contacts while tracking the retained original cyclic contact germs. -/
theorem exists_actual_periodic_meridian_deletion_retaining_cyclic_contact_germs_in_chart {C : Set ℍ}
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun y => (q y : ℂ)) t ≠ 0)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (g : Γ) (hDeck : ∀ t, q (t+1) = g • q t)
    (e : ℍ ≃ₜ ℂ) (hInv : ContDiff ℝ ∞ (fun x : ℂ => (e.symm x : ℂ)))
    (hFwd : ∀ z : ℍ, ContDiffAt ℝ ∞ (fun w : ℂ => e (UpperHalfPlane.ofComplex w)) (z : ℂ))
    (hCurve : ∀ p : ℝ → ℍ, ContDiff ℝ ∞ (fun x => (p x : ℂ)) → ContDiff ℝ ∞ (e ∘ p))
    (s : ℝ) {u v a b : ℝ}
    (huv : u < v) (hab : a < b) (hShort : b < a+1)
    (k : ℂ ≃ₜ ℍ) (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn π Ω)
    (hInside : π '' Ω ⊆ interior (imageDomain Γ C))
    (fixed : Set ℍ) (hFixed : Disjoint (π '' fixed) (π '' Ω)) (γ : Γ) :
    let rail (r : ℝ) := e.symm ⟨s, r⟩
    let A := k '' closedBall (0 : ℂ) 1
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let inclusion := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    ∀ (V : Set (OrbitSurface K)) (ray : ℝ → OrbitSurface K),
      IsOpen V → InjOn inclusion V → πK '' Ω ⊆ V → (∀ t, πK (q t) ∈ V) →
      IsClosedEmbedding ray → (∀ t, πK (rail t) = ray t) →
      (∀ x ∈ A, ∀ t, πK x = ray t → t ∈ Icc u v) →
      (Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray).Finite →
      A ⊆ Ω →
      ((q a = rail u ∧ q b = rail v) ∨ (q a = rail v ∧ q b = rail u)) →
      frontier A = q '' Icc a b ∪ rail '' Icc u v →
      Disjoint (π '' interior A) f.trace →
      Disjoint (π '' (rail '' Ioo u v)) f.trace →
      (∀ t ∈ Ioo a b, (e (q t)).re ≠ s) →
      deriv (fun t => (e (q t)).re) a ≠ 0 → deriv (fun t => (e (q t)).re) b ≠ 0 →
      ∃ (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
        (∀ x, p x = M.coverLift (1,q x)) ∧ (∀ x, p (x+1) = g • p x) ∧
        ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ (∀ x, deriv (fun y => (p y : ℂ)) x ≠ 0) ∧
        InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧
        (∀ (t : unitInterval) z, z ∈ fixed → M.coverLift (t,z) = z) ∧
        (∀ (t : unitInterval) z, π z ∉ π '' Ω → M.coverLift (t,z) = z) ∧
        (∀ t, πK (p t) ∈ V) ∧ (Ico (0 : ℝ) 1 ∩ (πK ∘ p) ⁻¹' range ray).Finite ∧
        (Ico (0 : ℝ) 1 ∩ (πK ∘ p) ⁻¹' range ray).ncard + 2 =
          (Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray).ncard ∧
        ∀ t ∈ Ico (0 : ℝ) 1 ∩ (πK ∘ p) ⁻¹' range ray,
          πK (q t) ∈ range ray ∧ p =ᶠ[𝓝 t] q := by
  let W (r : ℝ) := e.symm ⟨s, r⟩
  let A := k '' closedBall (0 : ℂ) 1
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let πK := OrbitSurface.projection K
  let inclusion := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
  change ∀ (V : Set (OrbitSurface K)) (ray : ℝ → OrbitSurface K), IsOpen V → InjOn inclusion V → _
  intro V ray hV hIV hΩV hOldV hRay hLift hHits hFinite hA hFeet hFront hCap hOff hNo hDa hDb
  let select (l r : ℝ) (U : Set ℍ) := ∃ D O : Set (OrbitSurface Γ),
    IsClosed D ∧ π '' U ⊆ D ∧ D ⊆ O ∧ O ⊆ inclusion '' V ∧
    ∀ y ∈ V, inclusion y ∈ O →
      (y ∈ range ray ↔ inclusion y ∈ (π '' (W '' Icc l r)) ∩ O)
  have hCompact : IsCompact A := (isCompact_closedBall _ _).image k.continuous
  have hSelect (l r : ℝ) (hl : l < u) (hr : v < r) (hRail : MapsTo W (Icc l r) Ω) :
      ∃ U : Set ℍ, IsOpen U ∧ A ⊆ U ∧ U ⊆ Ω ∧ select l r U := by
    obtain ⟨O,hO,hAO,hOΩ,hOV,hOLocal⟩ := exists_actual_meridian_support_restricted_to_cyclic_clip
      γ Ω A hΩ hA W hl hr hRail V ray hIV hΩV hRay hLift hHits
    obtain ⟨D,hD,hAD,hDO⟩ := exists_compact_between hCompact hO hAO
    exact ⟨interior D,isOpen_interior,hAD,interior_subset.trans (hDO.trans hOΩ),
      π '' D,π '' O,(hD.image (OrbitSurface.continuous_projection Γ)).isClosed,
      image_mono interior_subset,image_mono hDO,hOV,hOLocal⟩
  obtain ⟨l,r,U,M,p,_,_,hUΩ,⟨D,O,hD,hUD,hDO,hOV,hOLocal⟩,hp,hpD,hpC,hpR,hpI,hFix,hOutside,hOldWithin,hCount,hNew⟩ :=
    exists_actual_periodic_meridian_deletion_in_charted_selected_sheet Γ
      f hf q hq hReg hProj hSimple g hDeck e hInv hFwd hCurve s huv hab hShort k Ω hΩ hInj hInside fixed hFixed
      select hA hFeet hFront hCap hOff hNo hDa hDb hSelect
  let clip := π '' (W '' Icc l r)
  let Uproj := π '' U
  let T := clip ∩ Uproj
  have hUO : Uproj ⊆ O := hUD.trans hDO
  have hULocal (y : OrbitSurface K) (hy : y ∈ V) (hyU : inclusion y ∈ Uproj) :
      y ∈ range ray ↔ inclusion y ∈ T :=
    (hOLocal y hy (hUO hyU)).trans ⟨fun h => ⟨h.1,hyU⟩,fun h => ⟨h.1,hUO h.2⟩⟩
  have hEqOld : Ico (0 : ℝ) 1 ∩ (π ∘ q) ⁻¹' T = Ico (0 : ℝ) 1 ∩ (π ∘ q) ⁻¹' clip := by
    ext t
    change (t ∈ Ico (0 : ℝ) 1 ∧ π (q t) ∈ clip ∩ Uproj) ↔ (t ∈ Ico (0 : ℝ) 1 ∧ π (q t) ∈ clip)
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hOldWithin t h.1 h.2⟩⟩
  have hCount' : (Ico (0 : ℝ) 1 ∩ (π ∘ q) ⁻¹' T).ncard = 2 := hEqOld.symm ▸ hCount
  have hNew' : Disjoint (Ico (0 : ℝ) 1) ((π ∘ p) ⁻¹' T) := hNew.mono_right (preimage_mono inter_subset_left)
  have hP : p = (fun t => M.coverLift (1,q t)) := funext hp
  obtain ⟨hNewV,hNewFin,hNewEq,hNewCount⟩ := actual_bounded_meridian_deletion_exact_original_cyclic_contacts
    γ M q Uproj T inter_subset_right hOutside V (range ray) hV hIV (hUO.trans hOV) hOldV hULocal
    hCount' (hP ▸ hNew') hFinite
  refine ⟨M,p,hp,hpD,hpC,hpR,hpI,hFix,fun t z hz => hOutside t z (fun h => hz (image_mono hUΩ h)),?_⟩
  rw [hP]
  refine ⟨hNewV,hNewFin,hNewCount,?_⟩
  intro t ht
  have he := hNewEq.subset ht
  change (t ∈ Ico (0 : ℝ) 1 ∧ πK (q t) ∈ range ray) ∧
    t ∉ Ico (0 : ℝ) 1 ∩ (π ∘ q) ⁻¹' T at he
  have hDt : π (q t) ∉ D := by
    intro hMemD
    have hEq : inclusion (πK (q t)) = π (q t) :=
      SubgroupLoops.inclusion_projection K Γ (Subgroup.zpowers_le.mpr γ.property) (q t)
    have hOldClip : π (q t) ∈ clip := by
      have hOldO : inclusion (πK (q t)) ∈ O := hEq.symm ▸ hDO hMemD
      have hOld := ((hOLocal _ (hOldV t) hOldO).mp he.1.2).1
      exact hEq ▸ hOld
    exact he.2 ⟨he.1.1,hOldClip,hOldWithin t he.1.1 hOldClip⟩
  have hqCont : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  have hCont : Continuous (π ∘ q) := (OrbitSurface.continuous_projection Γ).comp hqCont
  refine ⟨he.1.2,?_⟩
  filter_upwards [hCont.continuousAt.eventually (hD.isOpen_compl.mem_nhds hDt)] with x hx
  exact hOutside 1 (q x) (fun h => hx (hUD h))

/-- Local physical deletion preserves the original parameter germ at every
retained cyclic contact. The support is chosen inside a closed compact set
contained in the larger clip-adapted neighborhood. -/
theorem exists_actual_periodic_meridian_deletion_retaining_cyclic_contact_germs_of_clean_cap {C : Set ℍ}
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun y => (q y : ℂ)) t ≠ 0)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (g : Γ) (hDeck : ∀ t, q (t+1) = g • q t)
    (frame : SL(2, ℝ)) (s : ℝ) {u v a b : ℝ}
    (huv : u < v) (hab : a < b) (hShort : b < a+1)
    (k : ℂ ≃ₜ ℍ) (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn π Ω)
    (hInside : π '' Ω ⊆ interior (imageDomain Γ C))
    (fixed : Set ℍ) (hFixed : Disjoint (π '' fixed) (π '' Ω)) (γ : Γ) :
    let e := originalFermiSecantChart frame
    let rail (r : ℝ) := frame • WP.V5.Stage1.FermiCollar.fermiPoint r s
    let A := k '' closedBall (0 : ℂ) 1
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let inclusion := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    ∀ (V : Set (OrbitSurface K)) (ray : ℝ → OrbitSurface K),
      IsOpen V → InjOn inclusion V → πK '' Ω ⊆ V → (∀ t, πK (q t) ∈ V) →
      IsClosedEmbedding ray → (∀ t, πK (rail t) = ray t) →
      (∀ x ∈ A, ∀ t, πK x = ray t → t ∈ Icc u v) →
      (Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray).Finite →
      A ⊆ Ω →
      ((q a = rail u ∧ q b = rail v) ∨ (q a = rail v ∧ q b = rail u)) →
      frontier A = q '' Icc a b ∪ rail '' Icc u v →
      Disjoint (π '' interior A) f.trace →
      Disjoint (π '' (rail '' Ioo u v)) f.trace →
      (∀ t ∈ Ioo a b, (e (q t)).re ≠ s) →
      deriv (fun t => (e (q t)).re) a ≠ 0 → deriv (fun t => (e (q t)).re) b ≠ 0 →
      ∃ (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
        (∀ x, p x = M.coverLift (1,q x)) ∧ (∀ x, p (x+1) = g • p x) ∧
        ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ (∀ x, deriv (fun y => (p y : ℂ)) x ≠ 0) ∧
        InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧
        (∀ (t : unitInterval) z, z ∈ fixed → M.coverLift (t,z) = z) ∧
        (∀ (t : unitInterval) z, π z ∉ π '' Ω → M.coverLift (t,z) = z) ∧
        (∀ t, πK (p t) ∈ V) ∧ (Ico (0 : ℝ) 1 ∩ (πK ∘ p) ⁻¹' range ray).Finite ∧
        (Ico (0 : ℝ) 1 ∩ (πK ∘ p) ⁻¹' range ray).ncard + 2 =
          (Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray).ncard ∧
        ∀ t ∈ Ico (0 : ℝ) 1 ∩ (πK ∘ p) ⁻¹' range ray,
          πK (q t) ∈ range ray ∧ p =ᶠ[𝓝 t] q := by
  let e := originalFermiSecantChart frame
  have hPoint (t : ℝ) :
      e.symm ⟨s, t⟩ = frame • WP.V5.Stage1.FermiCollar.fermiPoint t s := by
    apply e.injective
    rw [e.apply_symm_apply, originalFermiSecantChart_point]
  simpa only [hPoint] using
    exists_actual_periodic_meridian_deletion_retaining_cyclic_contact_germs_in_chart Γ
      f hf q hq hReg hProj hSimple g hDeck e (originalFermiSecantChart_contDiff_inverse frame)
      (originalFermiSecantChart_contDiffAt_upper frame) (originalFermiSecantChart_contDiff_curve frame)
      s huv hab hShort k Ω hΩ hInj hInside fixed hFixed γ


/-- A clean cap on the literal original lift admits a physical cut
motion that removes exactly two crossings of the whole cyclic meridian.
The clip and support are selected jointly from the original cap. -/
theorem exists_actual_periodic_meridian_deletion_of_clean_cyclic_cap {C : Set ℍ}
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun y => (q y : ℂ)) t ≠ 0)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (g : Γ) (hDeck : ∀ t, q (t+1) = g • q t)
    (frame : SL(2, ℝ)) (s : ℝ) {u v a b : ℝ}
    (huv : u < v) (hab : a < b) (hShort : b < a+1)
    (k : ℂ ≃ₜ ℍ) (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn π Ω)
    (hInside : π '' Ω ⊆ interior (imageDomain Γ C))
    (fixed : Set ℍ) (hFixed : Disjoint (π '' fixed) (π '' Ω)) (γ : Γ) :
    let e := originalFermiSecantChart frame
    let rail (r : ℝ) := frame • WP.V5.Stage1.FermiCollar.fermiPoint r s
    let A := k '' closedBall (0 : ℂ) 1
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let inclusion := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    ∀ (V : Set (OrbitSurface K)) (ray : ℝ → OrbitSurface K),
      IsOpen V → InjOn inclusion V → πK '' Ω ⊆ V → (∀ t, πK (q t) ∈ V) →
      IsClosedEmbedding ray → (∀ t, πK (rail t) = ray t) →
      (∀ x ∈ A, ∀ t, πK x = ray t → t ∈ Icc u v) →
      (Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray).Finite →
      A ⊆ Ω →
      ((q a = rail u ∧ q b = rail v) ∨ (q a = rail v ∧ q b = rail u)) →
      frontier A = q '' Icc a b ∪ rail '' Icc u v →
      Disjoint (π '' interior A) f.trace →
      Disjoint (π '' (rail '' Ioo u v)) f.trace →
      (∀ t ∈ Ioo a b, (e (q t)).re ≠ s) →
      deriv (fun t => (e (q t)).re) a ≠ 0 → deriv (fun t => (e (q t)).re) b ≠ 0 →
      ∃ (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
        (∀ x, p x = M.coverLift (1,q x)) ∧ (∀ x, p (x+1) = g • p x) ∧
        ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ (∀ x, deriv (fun y => (p y : ℂ)) x ≠ 0) ∧
        InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧
        (∀ (t : unitInterval) z, z ∈ fixed → M.coverLift (t,z) = z) ∧
        (∀ (t : unitInterval) z, π z ∉ π '' Ω → M.coverLift (t,z) = z) ∧
        (∀ t, πK (p t) ∈ V) ∧ (Ico (0 : ℝ) 1 ∩ (πK ∘ p) ⁻¹' range ray).Finite ∧
        (Ico (0 : ℝ) 1 ∩ (πK ∘ p) ⁻¹' range ray).ncard + 2 =
          (Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray).ncard := by
  intro e rail A K πK inclusion V ray hV hIV hΩV hOldV hRay hLift hHits hFinite hA hFeet hFront hCap hOff hNo hDa hDb
  obtain ⟨M,p,hp,hpD,hpC,hpR,hpI,hFix,hOutside,hpV,hFin,hCount,_⟩ :=
    exists_actual_periodic_meridian_deletion_retaining_cyclic_contact_germs_of_clean_cap Γ
      f hf q hq hReg hProj hSimple g hDeck frame s huv hab hShort k Ω hΩ hInj hInside fixed hFixed γ
      V ray hV hIV hΩV hOldV hRay hLift hHits hFinite hA hFeet hFront hCap hOff hNo hDa hDb
  exact ⟨M,p,hp,hpD,hpC,hpR,hpI,hFix,hOutside,hpV,hFin,hCount⟩

end WP.Spectral.RelativeGeodesic
