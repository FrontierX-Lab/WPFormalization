import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspSingleSeamSupport
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiGraphFlatInterval
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualMeridianGraphMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCyclicContactTransfer

/-! Flatten the entire active interval of the unique original seam.
The two exact terminal margins bound the rest of the written period. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Filter Function Metric Set Topology Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.FermiCollar
open WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

private theorem original_cusp_period_step (P γ : SL(2, ℝ)) (L : ℝ)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L)
    (flip : Bool) (q : ℝ → ℍ) (hDeck : ∀ t, q (t + 1) = γ • q t) (t : ℝ) :
    originalCuspSecantChart P flip (q (t + 1)) =
      originalCuspSecantChart P flip (q t) + (L : ℂ) := by
  rw [hDeck, originalCuspSecantChart_deck_add P γ flip L hForm]

private theorem original_transverse_cusp_meridian_germ
    (P : SL(2, ℝ)) (flip : Bool) (q : ℝ → ℍ)
    (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ))) (x₀ : ℝ) :
    let e := originalCuspSecantChart P flip
    let θ (x : ℝ) := (e (q x)).re
    deriv θ x₀ ≠ 0 → ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      ∀ᶠ x in 𝓝 x₀, q x = originalCuspChartPoint P flip (f (θ x)) (θ x) := by
  let e := originalCuspSecantChart P flip
  let θ (x : ℝ) := (e (q x)).re
  let ρ (x : ℝ) := (e (q x)).im
  have hEq := originalCuspSecantChart_contDiff_curve P flip q hq
  have hSmoothAngle : ContDiff ℝ ∞ (Complex.reCLM ∘ (⇑e ∘ q)) := Complex.reCLM.contDiff.comp hEq
  have hθ : ContDiff ℝ ∞ θ := hSmoothAngle
  have hρ : ContDiff ℝ ∞ ρ := Complex.imCLM.contDiff.comp hEq
  change deriv θ x₀ ≠ 0 → _
  intro hDer
  obtain ⟨inv, _, hLeft, hRight⟩ := exists_smooth_local_inverse_neighborhood
    (Eventually.of_forall fun x => hθ.contDiffAt (x := x)) hDer
  have hInv : ∀ᶠ s in 𝓝 (θ x₀), ContDiffAt ℝ ∞ (ρ ∘ inv) s := by
    filter_upwards [hRight] with s hs
    exact hρ.contDiffAt.comp s hs.2
  obtain ⟨f, hf, hfEq⟩ := exists_global_smooth_real_germ hInv
  refine ⟨f, hf, ?_⟩
  filter_upwards [hLeft, hθ.continuous.continuousAt.eventually hfEq] with x hx he
  have hr : ρ x = f (θ x) := by simpa only [Function.comp_apply, hx] using he
  apply e.injective
  rw [originalCuspSecantChart_chartPoint]
  exact Complex.ext rfl hr


private theorem derivative_pos_at_original_entering_seam (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (t₀ : ℝ) (hDer : deriv θ t₀ ≠ 0)
    (hRight : ∀ t ∈ Ioo t₀ (t₀+1), θ t₀ < θ t) : 0 < deriv θ t₀ := by
  by_contra! h
  have hNeg : deriv θ t₀ < 0 := lt_of_le_of_ne h hDer
  have hN : {t : ℝ | deriv θ t < 0} ∈ 𝓝 t₀ :=
    ((isOpen_lt (hθ.continuous_deriv (by simp)) continuous_const).mem_nhds hNeg)
  obtain ⟨ε,hε,hεN⟩ := Metric.mem_nhds_iff.mp hN
  let x := t₀ + min (ε/2) (1/2)
  have hxL : t₀ < x := lt_add_of_pos_right _ (lt_min (half_pos hε) (by norm_num))
  have hxR : x < t₀ + 1 := by
    have hmin : min (ε/2) (1/2) ≤ (1/2 : ℝ) := min_le_right _ _
    change t₀ + min (ε/2) (1/2) < t₀ + 1
    linarith
  have hAnti : StrictAntiOn θ (Icc t₀ x) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hθ.continuous.continuousOn
    intro t ht
    have ht' : t ∈ Icc t₀ x := interior_subset ht
    have htx : t-t₀ ≤ ε/2 := by
      have hbound : x ≤ t₀+ε/2 := by
        have hm : min (ε/2) (1/2) ≤ ε/2 := min_le_left _ _
        change t₀+min (ε/2) (1/2) ≤ t₀+ε/2
        linarith
      linarith [ht'.2,hbound]
    apply hεN
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht'.1)]
    exact htx.trans_lt (half_lt_self hε)
  exact (hRight x ⟨hxL,hxR⟩).not_gt (hAnti ⟨le_rfl,hxL.le⟩ ⟨hxL.le,le_rfl⟩ hxL)

/-- A native motion of the single protected original cusp seam creates
precise flat margins on both ends of the remaining arc. The original
angular function is retained globally and the whole interior between
the margins remains strictly above the target. -/
theorem exists_actual_cusp_motion_to_exact_flat_margins {ι : Type*} [Finite ι]
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    (γ : Γ) (P : SL(2, ℝ)) (L : ℝ) (hL : 0 < L)
    (hForm : inFrame P γ.val = unipotent L ∨ inFrame P γ.val = -unipotent L) (flip : Bool) (s R : ℝ)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun x => (q x : ℂ)) t ≠ 0)
    (hDeck : ∀ t, q (t+1) = γ • q t)
    (hSimple : InjOn (OrbitSurface.projection Γ ∘ q) (Ico (0 : ℝ) 1))
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (t₀ : ℝ) (n : ℤ) :
    let π := OrbitSurface.projection Γ
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    let e := original_cusp_jordan_rendering γ.val P L hL.ne' hForm flip
    let fR (t : ℝ) := (e (πK (q t))).val
    let B := (fun x : OrbitSurface K => (e x).val) ⁻¹' (closedRegion (range fR) \ ball 0 (Real.exp R))
    let ray (r : ℝ) := πK (originalCuspChartPoint P flip r s)
    let S := Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray
    let d := originalCuspSecantChart P flip
    let θ (t : ℝ) := (d (q t)).re
    ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) →
      B ⊆ V → (∀ i, Disjoint (fixed i).trace (p '' B)) →
      IsJordanCurve (range fR) → (0 : Plane) ∈ inside (range fR) → (∀ t, Real.exp R < ‖fR t‖) →
      S = {t₀} → θ t₀ = s+(n : ℝ)*L → deriv θ t₀ ≠ 0 →
      (∀ t ∈ Ioo t₀ (t₀+1), θ t₀ < θ t) →
      ∃ (D : Set ℍ) (M : CompactCutIsotopy Γ C) (w : ℝ → ℍ) (l u v h : ℝ),
        l < u ∧ u < t₀ ∧ t₀ < v ∧ v < h ∧ h < l+1 ∧
        IsCompact D ∧ πK '' D ⊆ V ∧ (∀ i, Disjoint (fixed i).trace (π '' D)) ∧
        (∀ (t : unitInterval) x, π x ∉ π '' D → M.coverLift (t,x) = x) ∧
        (∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t,x) = x) ∧
        (∀ t, w t = M.coverLift (1,q t)) ∧ (∀ t, w (t+1) = γ • w t) ∧
        ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun x => (w x : ℂ)) t ≠ 0) ∧
        InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧ (∀ t, (d (w t)).re = θ t) ∧ (∀ t, πK (w t) ∈ V) ∧
        StrictMonoOn θ (Icc l h) ∧ θ v < θ (u+1) ∧
        (∀ t ∈ Icc u v, (d (w t)).im = R) ∧ (∀ t ∈ Icc (u+1) (v+1), (d (w t)).im = R) ∧
        ∀ t ∈ Ioo v (u+1), R < (d (w t)).im := by
  let π := OrbitSurface.projection Γ
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let hK : K ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let πK := OrbitSurface.projection K
  let p := SubgroupLoops.inclusion K Γ hK
  let e := original_cusp_jordan_rendering γ.val P L hL.ne' hForm flip
  let c (x : OrbitSurface K) := (e x).val
  let fR (t : ℝ) := c (πK (q t))
  let B := c ⁻¹' (closedRegion (range fR) \ ball 0 (Real.exp R))
  let d := originalCuspSecantChart P flip
  let θ (t : ℝ) := (d (q t)).re
  let ρ (t : ℝ) := (d (q t)).im
  change ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) → _
  intro V hV hIV hVInside hBV hProtect hJ hOrigin hOuter hOnly hAngle hTrans hRight
  have hSmoothAngle : ContDiff ℝ ∞ (Complex.reCLM ∘ (⇑d ∘ q)) := Complex.reCLM.contDiff.comp
    (originalCuspSecantChart_contDiff_curve P flip q hq)
  have hθ : ContDiff ℝ ∞ θ := hSmoothAngle
  have hQCont : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  have hDer : 0 < deriv θ t₀ := derivative_pos_at_original_entering_seam θ hθ t₀ hTrans hRight
  obtain ⟨f,hf,hGraph⟩ := original_transverse_cusp_meridian_germ P flip q hq t₀ hTrans
  have hNearDer : ∀ᶠ t in 𝓝 t₀, 0 < deriv θ t :=
    (isOpen_lt continuous_const (hθ.continuous_deriv (by simp))).mem_nhds hDer
  have hNearθ : ∀ᶠ t in 𝓝 t₀, θ t ∈ Ioo (θ t₀-L/4) (θ t₀+L/4) :=
    hθ.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩)
  have hNear : ∀ᶠ t in 𝓝 t₀, (0 < deriv θ t ∧ θ t ∈ Ioo (θ t₀-L/4) (θ t₀+L/4)) ∧
      q t = originalCuspChartPoint P flip (f (θ t)) (θ t) := (hNearDer.and hNearθ).and hGraph
  obtain ⟨ε,hε,hεN⟩ := Metric.mem_nhds_iff.mp hNear
  let δ := min (ε/2) (1/8)
  let l := t₀-δ
  let h := t₀+δ
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ₀ : δ ≤ 1/8 := min_le_right _ _
  have hδ₁ : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hl : l < t₀ := sub_lt_self _ hδ
  have hh : t₀ < h := lt_add_of_pos_right _ hδ
  have hShort : h < l+1 := by dsimp only [h,l]; linarith
  have hNear' (t : ℝ) (ht : t ∈ Icc l h) : t ∈ {t : ℝ | (0 < deriv θ t ∧ θ t ∈ Ioo (θ t₀-L/4) (θ t₀+L/4)) ∧
      q t = originalCuspChartPoint P flip (f (θ t)) (θ t)} := by
    apply hεN
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by have := ht.1; change t₀-δ ≤ t at this; linarith,by have := ht.2; change t ≤ t₀+δ at this; linarith⟩
  have hMono : StrictMonoOn θ (Icc l h) := strictMonoOn_of_deriv_pos (convex_Icc _ _) hθ.continuous.continuousOn
    (fun t ht => (hNear' t (interior_subset ht)).1.1)
  have hRadius (t : ℝ) : R < ρ t := by
    have hPoint : q t = originalCuspChartPoint P flip (ρ t) (θ t) := by
      apply d.injective
      rw [originalCuspSecantChart_chartPoint]
    have hExp : ‖fR t‖ = Real.exp (ρ t) := by
      change ‖c (πK (q t))‖ = _
      rw [hPoint]
      exact (original_cusp_rendered_meridian_segment γ.val P L hL.ne' hForm flip (θ t)).1 (ρ t)
    exact Real.exp_lt_exp.mp (hExp ▸ hOuter t)
  have hGraph' (t : ℝ) (ht : t ∈ Icc l h) : q t = originalCuspChartPoint P flip (f (θ t)) (θ t) := (hNear' t ht).2
  have hρ (t : ℝ) (ht : t ∈ Icc l h) : ρ t = f (θ t) := by
    have he := congrArg (fun z => (d z).im) (hGraph' t ht)
    simpa only [d,originalCuspSecantChart_chartPoint] using he
  have ht₀ : t₀ ∈ Icc l h := ⟨hl.le,hh.le⟩
  obtain ⟨U,W,hU,hW,hWU,hInjU,hUIn,hUV,hQU,hRρ,hRailW,hUnique,hAway⟩ :=
    exists_actual_cusp_single_seam_inner_support (C := C) γ P L hL.ne' hForm flip s R q hQCont hDeck hSimple fixed t₀ n
      hl hh hShort V hV hIV hVInside hBV hProtect hJ hOrigin hOuter hOnly hAngle
  let rail (r : ℝ) := originalCuspChartPoint P flip r (θ t₀)
  have hRailC : Continuous rail := d.symm.continuous.comp
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨D,hDCompact,hRailD,hDW⟩ := exists_compact_between (isCompact_Icc.image hRailC) hW hRailW
  have hDU : D ⊆ U := hDW.trans hWU
  let W₀ := interior D
  have hW₀W : W₀ ⊆ W := interior_subset.trans hDW
  let T := π ⁻¹' (⋃ i, (fixed i).trace)
  have hFree : Disjoint (π '' T) (π '' W₀) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (hUnique i) hi (image_mono (hW₀W.trans hWU) hy)
  have hlh : l < h := hl.trans hh
  have hImage : Icc (θ l) (θ h) ⊆ θ '' Icc l h := intermediate_value_Icc hlh.le hθ.continuous.continuousOn
  have hRad (x : ℝ) (hx : x ∈ Icc (θ l) (θ h)) : R < f x := by
    obtain ⟨t,ht,rfl⟩ := hImage hx
    exact (hρ t ht) ▸ hRadius t
  have hGraphU (x : ℝ) (hx : x ∈ Icc (θ l) (θ h)) : originalCuspChartPoint P flip (f x) x ∈ U := by
    obtain ⟨t,ht,rfl⟩ := hImage hx
    rw [←hGraph' t ht]
    exact hQU ⟨t,ht,rfl⟩
  have hSeg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : originalCuspChartPoint P flip (f (θ t₀)+t*(R-f (θ t₀))) (θ t₀) ∈ W₀ := by
    rw [←hρ t₀ ht₀]
    apply hRailD
    refine ⟨ρ t₀+t*(R-ρ t₀),?_,rfl⟩
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hRρ.le)],
      by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hRρ.le)]⟩
  obtain ⟨c',d',g,M,hcL,hc,hD,hDh,_,hFlat,hOuter',hOut,hAction,hFixed⟩ :=
    exists_actual_flat_interval_motion_in_chart_with_inner_support U W₀ hU isOpen_interior
      (hW₀W.trans hWU) hInjU hUIn d (originalCuspSecantChart_contDiff_inverse P flip)
      (originalCuspSecantChart_contDiffAt_upper P flip) f hf ⟨hMono ⟨le_rfl,hlh.le⟩ ht₀ hl,hMono ht₀ ⟨hlh.le,le_rfl⟩ hh⟩ R hRad hGraphU hSeg T hFree
  obtain ⟨u,hu,huEq⟩ := hImage ⟨hcL.le,(hc.trans (hD.trans hDh)).le⟩
  obtain ⟨v,hv,hvEq⟩ := hImage ⟨(hcL.trans (hc.trans hD)).le,hDh.le⟩
  have hlu : l < u := by
    apply lt_of_le_of_ne hu.1
    intro hEq
    exact hcL.ne (hEq ▸ huEq)
  have hu₀ : u < t₀ := by
    by_contra! he
    exact (hc.not_ge (huEq ▸ hMono.monotoneOn ht₀ hu he))
  have hv₀ : t₀ < v := by
    by_contra! he
    exact (hD.not_ge (hvEq ▸ hMono.monotoneOn hv ht₀ he))
  have hvh : v < h := by
    apply lt_of_le_of_ne hv.2
    intro he
    exact hDh.ne (he ▸ hvEq.symm)
  let w (t : ℝ) := M.coverLift (1,q t)
  let θw (t : ℝ) := (d (w t)).re
  let ρw (t : ℝ) := (d (w t)).im
  have hWDeck (t : ℝ) : w (t+1) = γ • w t := by
    change M.coverLift (1,q (t+1)) = _
    rw [hDeck,M.coverLift_smul]
  have hWGraph (t : ℝ) (ht : t ∈ Icc l h) : w t = originalCuspChartPoint P flip (g (θ t)) (θ t) := by
    have he := hAction (θ t) ⟨hMono.monotoneOn ⟨le_rfl,hlh.le⟩ ht ht.1,
      hMono.monotoneOn ht ⟨hlh.le,le_rfl⟩ ht.2⟩
    exact (congrArg (fun z => M.coverLift (1,z)) (hGraph' t ht)).trans he
  have hθw (t : ℝ) (ht : t ∈ Icc l h) : θw t = θ t := by
    have he := congrArg (fun z => (d z).re) (hWGraph t ht)
    simpa only [d,originalCuspSecantChart_chartPoint] using he
  have hρw (t : ℝ) (ht : t ∈ Icc l h) : ρw t = g (θ t) := by
    have he := congrArg (fun z => (d z).im) (hWGraph t ht)
    simpa only [d,originalCuspSecantChart_chartPoint] using he
  have hPeriodic (t : ℝ) : θ (t+1) = θ t+L := by
    have he := congrArg Complex.re (original_cusp_period_step P γ.val L hForm flip q hDeck t)
    simpa only [Complex.add_re,Complex.ofReal_re] using he
  have hPeriodicW (t : ℝ) : θw (t+1) = θw t+L := by
    have he := congrArg Complex.re (original_cusp_period_step P γ.val L hForm flip w hWDeck t)
    simpa only [Complex.add_re,Complex.ofReal_re] using he
  have hPeriodicρ (t : ℝ) : ρw (t+1) = ρw t := by
    have he := congrArg Complex.im (original_cusp_period_step P γ.val L hForm flip w hWDeck t)
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using he
  have hUnchanged (t : ℝ) (ht : t ∈ Icc h (l+1)) : w t = q t :=
    hOut 1 (q t) (fun he => disjoint_left.mp hAway ⟨t,ht,rfl⟩ (image_mono hW₀W he))
  have hDiff : Periodic (fun t => θw t-θ t) 1 := by
    intro t
    change θw (t+1)-θ (t+1) = θw t-θ t
    rw [hPeriodicW,hPeriodic]
    ring
  have hθEq (t : ℝ) : θw t = θ t := by
    obtain ⟨τ,hτ,he⟩ := hDiff.exists_mem_Ico zero_lt_one t l
    have hτEq : θw τ = θ τ := by
      by_cases hLe : τ ≤ h
      · exact hθw τ ⟨hτ.1,hLe⟩
      · exact congrArg (fun z => (d z).re) (hUnchanged τ ⟨(le_of_not_ge hLe),hτ.2.le⟩)
    change θw t-θ t = θw τ-θ τ at he
    rw [hτEq,sub_self] at he
    exact sub_eq_zero.mp he
  have hStepFlat (t : ℝ) (ht : t ∈ Icc u v) : ρw t = R := by
    have ht' : t ∈ Icc l h := ⟨hlu.le.trans ht.1,ht.2.trans hvh.le⟩
    rw [hρw t ht']
    exact hFlat _ ⟨huEq ▸ hMono.monotoneOn hu ht' ht.1,hvEq ▸ hMono.monotoneOn ht' hv ht.2⟩
  have hStrict (t : ℝ) (ht : t ∈ Icc l h) (hOutT : t ∉ Icc u v) : R < ρw t := by
    rw [hρw t ht]
    apply hOuter' _ ⟨hMono.monotoneOn ⟨le_rfl,hlh.le⟩ ht ht.1,hMono.monotoneOn ht ⟨hlh.le,le_rfl⟩ ht.2⟩
    intro he
    apply hOutT
    exact ⟨(hMono.le_iff_le hu ht).mp (huEq.symm ▸ he.1),(hMono.le_iff_le ht hv).mp (hvEq.symm ▸ he.2)⟩
  have hTarget (t : ℝ) (ht : t ∈ Ioo v (u+1)) : R < ρw t := by
    by_cases he : t ≤ h
    · exact hStrict t ⟨hv.1.trans ht.1.le,he⟩ (fun hx => ht.1.not_ge hx.2)
    by_cases he' : t ≤ l+1
    · have hEq : ρw t = ρ t := congrArg (fun z => (d z).im) (hUnchanged t ⟨le_of_not_ge he,he'⟩)
      exact hEq.symm ▸ hRadius t
    have ht' : t-1 ∈ Icc l h := ⟨by linarith,by linarith [ht.2,hu.2]⟩
    have hS := hStrict (t-1) ht' (fun hx => (by linarith [ht.2,hx.1] : False))
    have hEq : ρw t = ρw (t-1) := by simpa only [sub_add_cancel] using hPeriodicρ (t-1)
    exact hEq.symm ▸ hS
  have hNewθ : θ v < θ (u+1) := by
    rw [hPeriodic]
    linarith [(hNear' v hv).1.2.2,(hNear' u hu).1.2.1]
  have hDProj : πK '' D ⊆ V := (image_mono hDU).trans hUV
  have hBaseD : π '' D ⊆ p '' V := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨πK x,hDProj (mem_image_of_mem πK hx),SubgroupLoops.inclusion_projection K Γ hK x⟩
  have hSupportD (t : unitInterval) (x : ℍ) (hx : π x ∉ π '' D) : M.coverLift (t,x) = x :=
    hOut t x (fun h => hx (image_mono interior_subset h))
  have hWIn (t : ℝ) : πK (w t) ∈ V := by
    have hOld : πK (q t) ∈ V := by
      apply hBV
      refine ⟨Or.inl (mem_range_self t),?_⟩
      change fR t ∉ ball (0 : Plane) (Real.exp R)
      rw [mem_ball,dist_zero_right]
      exact (hOuter t).not_gt
    exact actual_cyclic_sheet_contains_supported_original_lift_motion γ M (π '' D) hSupportD V hV hIV hBaseD (q t) hOld 1
  obtain ⟨hw,hwr,hSimpleW⟩ := M.regular_endpoint_coverLift q hq hReg
  refine ⟨D,M,w,l,u,v,h,hlu,hu₀,hv₀,hvh,hShort,hDCompact,hDProj,(fun i => (hUnique i).mono_right (image_mono hDU)),
    hSupportD,(fun i t x hx => hFixed t x (mem_iUnion.mpr ⟨i,hx⟩)),(fun _ => rfl),hWDeck,hw,hwr,hSimpleW _ hSimple,
    hθEq,hWIn,hMono,hNewθ,hStepFlat,?_,hTarget⟩
  intro t ht
  have ht' : t-1 ∈ Icc u v := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have he : ρw t = ρw (t-1) := by simpa only [sub_add_cancel] using hPeriodicρ (t-1)
  exact he.trans (hStepFlat (t-1) ht')

end WP.Spectral.RelativeGeodesic
