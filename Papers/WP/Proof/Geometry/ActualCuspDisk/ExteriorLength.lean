import Papers.WP.Proof.Geometry.ActualCuspDisk.PhysicalExcision
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.MetricPathSlope

/-! The old metric speed is dominated by the actual new conformal
speed along every segment outside the cap interiors. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups Topology ENNReal Interval ContDiff

namespace WP.V5.Spectral.CuspDisk
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.SourceCuspFilling
open WP.V5.Spectral.FilledCapWeight WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.PlanarCutoffs WP.V5.Geometry.ConformalNormal
open WP.V5.Spectral.UniformInjectivityPath WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

theorem actual_curveSpeed_continuous (γ : ℝ → FilledPoint C.lift.group)
    (hγ : IsC1Curve (actualAtlas C) γ) : Continuous (curveSpeed (actualWeight C) γ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let p := γ t
  let H := (chartAt ℂ p) ∘ γ
  have ht : γ t ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have hRead := original_curve_speed_readout C γ hγ p t ht
  have hNear : ∀ᶠ r in 𝓝 t, γ r ∈ (chartAt ℂ p).source :=
    hγ.1.continuousAt.eventually ((chartAt ℂ p).open_source.mem_nhds ht)
  have hEq : curveSpeed (actualWeight C) γ =ᶠ[𝓝 t]
      fun r => Real.sqrt (pointCoefficient C p (H r)) * ‖fderiv ℝ H r 1‖ :=
    hNear.mono (fun r hr => (original_curve_speed_readout C γ hγ p r hr).2)
  have hc : ContinuousAt (pointCoefficient C p) (H t) :=
    ((pointCoefficient_smoothOn C p).contDiffAt
      ((chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source ht))).continuousAt
  have h1 : ContinuousAt (fun r => Real.sqrt (pointCoefficient C p (H r))) t :=
    Real.continuous_sqrt.continuousAt.comp (hc.comp hRead.1.continuousAt)
  have h2 : ContinuousAt (fun r => ‖fderiv ℝ H r 1‖) t :=
    ((hRead.1.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).norm
  exact (h1.mul h2).congr hEq.symm

theorem out_of_actual_caps_is_old (x : FilledPoint C.lift.group)
    (hx : ∀ j, x ∉ filledCapInteriorSet C j) :
    x = oldPoint C.lift.group ((oldInclusionPartial C.lift.group).symm x) := by
  cases x with
  | inl q =>
    change oldPoint C.lift.group q = oldPoint C.lift.group
      ((oldInclusionPartial C.lift.group).symm (oldPoint C.lift.group q))
    rw [oldPartial_symm_oldPoint]
  | inr c =>
    obtain ⟨j,rfl⟩ := (sourceCuspEquiv C).surjective c
    exfalso
    apply hx j
    have h0 : ‖(0 : ℂ)‖ < fillRadius := norm_zero.trans_lt (cuspDiskRadius_pos fillCut)
    refine ⟨⟨0,h0⟩, ?_, ?_⟩
    · change ‖(0 : ℂ)‖ < capRadius
      simpa only [norm_zero] using capRadius_positive
    · (simp [centerChart,newPoint]; rfl)

private theorem old_modified_factor_ge_one_of_outside (x : OrbitSurface C.lift.group)
    (hx : ∀ j, oldPoint C.lift.group x ∉ filledCapInteriorSet C j) :
    1 ≤ oldModifiedFactor C x := by
  have hNone (j : Fin C.atlas.count) :
      x ∉ cuspRegion C.lift.group normInnerCut (C.atlas.generator j) := by
    intro hj
    apply hx j
    have hRange : x ∈ range (classDiskMap C.lift.group normInnerCut normInnerCut_pos
        (sourceCuspEquiv C j)) := by
      rw [range_classDiskMap, sourceCuspEquiv_region]
      exact hj
    obtain ⟨z,rfl⟩ := hRange
    have hNorm : ‖z.val‖ < fillRadius := z.property.2.trans
      (cuspDiskRadius_strictMono normInnerCut_pos normInnerCut_lt_fillCut)
    let v : FillDisk := ⟨z.val,hNorm⟩
    refine ⟨v,z.property.2,?_⟩
    change centerChart C.lift.group (sourceCuspEquiv C j)
      (punctureInclusion (⟨z.val,z.property.1,hNorm⟩ : PuncturedDisk fillRadius)) = _
    rw [centerChart_puncture]
    exact congrArg (oldPoint C.lift.group) (classDiskMap_depth_compatible C.lift.group
      fillCut normInnerCut fillCut_pos normInnerCut_pos (sourceCuspEquiv C j)
      z.val ⟨z.property.1,hNorm⟩ z.property)
  rw [oldModifiedFactor, capFactor_eq_one C x hNone, one_mul]
  exact GlobalCollarFactor.globalFactor_ge_one C x

section

variable (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]

/-- Domination of actual old displacement along one exterior segment. The
proof only uses the old scalar tensor and the intrinsic speed readout. -/
theorem exterior_old_edist_le_curveSegment_of_readout
    (A : CountableAtlas (FilledPoint G)) (W : AtlasWeight (FilledPoint G) A)
    (γ : ℝ → FilledPoint G) (hγ : IsC1Curve A γ)
    (hContSpeed : Continuous (curveSpeed W γ))
    (coeff : FilledPoint G → ℂ → ℝ) (factor : OrbitSurface G → ℝ)
    (hCoeff : ∀ x z, coeff (oldPoint G x) z =
      factor (OrbitSurface.projection G (UpperHalfPlane.ofComplex z)) / z.im^2)
    (hPos : ∀ x, 0 < factor x)
    (hRead : ∀ (p : FilledPoint G) (t : ℝ), γ t ∈ (chartAt ℂ p).source →
      ContDiffAt ℝ 1 ((chartAt ℂ p) ∘ γ) t ∧
      curveSpeed W γ t = Real.sqrt (coeff p (chartAt ℂ p (γ t))) *
        ‖fderiv ℝ ((chartAt ℂ p) ∘ γ) t 1‖)
    (a b : ℝ) (hab : a ≤ b)
    (hExterior : ∀ t ∈ Icc a b,
      γ t = oldPoint G ((oldInclusionPartial G).symm (γ t)) ∧
        1 ≤ factor ((oldInclusionPartial G).symm (γ t))) :
    let q := (oldInclusionPartial G).symm ∘ γ
    edist (q a) (q b) ≤ curveSegmentLength W γ a b := by
  intro q
  let g := curveSpeed W γ
  have hg : Continuous g := hContSpeed
  have hOld (t : ℝ) (ht : t ∈ Icc a b) : γ t = oldPoint G (q t) := (hExterior t ht).1
  have hCont : ContinuousOn q (Icc a b) := by
    apply (oldInclusionPartial G).continuousOn_symm.comp hγ.1.continuousOn
    intro t ht
    rw [hOld t ht, oldInclusionPartial_target]
    exact mem_range_self (q t)
  have hReal : dist (q b) (q a) ≤ ∫ t in a..b, g t := by
    apply dist_le_integral_of_right_speed_bound q g hab hCont hg
    intro t ht ε hε
    let p := oldPoint G (q t)
    let H := (chartAt ℂ p) ∘ γ
    have htOld := hOld t ⟨ht.1,ht.2.le⟩
    have hMem : γ t ∈ (chartAt ℂ p).source := htOld ▸ mem_chart_source ℂ p
    have hNear : ∀ᶠ r in 𝓝[>] t, γ r ∈ (chartAt ℂ p).source :=
      nhdsWithin_le_nhds (hγ.1.continuousAt.eventually ((chartAt ℂ p).open_source.mem_nhds hMem))
    have hRead := hRead p t hMem
    have hHD : ContDiffAt ℝ 1 H t := hRead.1
    have hLift (r : ℝ) (hr : γ r ∈ (chartAt ℂ p).source) :
        0 < (H r).im ∧ q r = OrbitSurface.projection G (UpperHalfPlane.ofComplex (H r)) := by
      have hTarget : H r ∈ (chartAt ℂ (q t)).target := by
        have hh := (chartAt ℂ p).map_source hr
        change H r ∈ (oldFilledChart G (q t)).target at hh
        rwa [oldFilledChart_target] at hh
      refine ⟨oldChart_target_im G _ _ hTarget, ?_⟩
      change (oldInclusionPartial G).symm (γ r) = _
      have he : (chartAt ℂ p).symm (H r) = γ r := (chartAt ℂ p).left_inv hr
      conv_lhs => rw [← he]
      change (oldInclusionPartial G).symm
        ((oldFilledChart G (q t)).symm (H r)) = _
      rw [oldFilledChart_symm_apply, oldPartial_symm_oldPoint, oldChart_inverse]
    have hGpos := (hLift t hMem).1
    have hAtDom : 1 ≤ factor (q t) := (hExterior t ⟨ht.1,ht.2.le⟩).2
    have hSpeed : ‖deriv H t‖ / (H t).im ≤ g t := by
      have hCoeff : 1 / (H t).im ≤ Real.sqrt (coeff p (H t)) := by
        rw [show coeff p (H t) = factor (OrbitSurface.projection G (UpperHalfPlane.ofComplex (H t))) / (H t).im^2 from hCoeff _ _,
          ← (hLift t hMem).2,
          Real.sqrt_div (hPos _).le, Real.sqrt_sq hGpos.le]
        exact div_le_div_of_nonneg_right (by simpa using Real.sqrt_le_sqrt hAtDom) hGpos.le
      change _ ≤ curveSpeed W γ t
      rw [hRead.2, show chartAt ℂ p (γ t) = H t from rfl, fderiv_apply_one_eq_deriv]
      calc
        _ = (1 / (H t).im) * ‖deriv H t‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _)
    have hFilters : 𝓝[>] t ≤ 𝓝[≠] t :=
      nhdsWithin_mono t (fun _ (hr : _ ∈ Ioi t) => by
        simpa only [mem_compl_iff,mem_singleton_iff] using hr.ne')
    have hSlope : Tendsto (slope H t) (𝓝[>] t) (𝓝 (deriv H t)) :=
      (hHD.differentiableAt (by norm_num)).hasDerivAt.tendsto_slope.mono_left hFilters
    have hCoord : Tendsto (fun r => (H r).im) (𝓝[>] t) (𝓝 (H t).im) :=
      (Complex.continuous_im.continuousAt.comp hHD.continuousAt).continuousWithinAt
    have hDen : Tendsto (fun r => Real.sqrt ((H r).im * (H t).im))
        (𝓝[>] t) (𝓝 (H t).im) := by
      have hh := Real.continuous_sqrt.continuousAt.tendsto.comp (hCoord.mul_const (H t).im)
      rwa [Real.sqrt_mul_self hGpos.le] at hh
    have hQuot := hSlope.norm.div hDen hGpos.ne'
    have hUpper : ∀ᶠ r in 𝓝[>] t,
        ‖slope H t r‖ / Real.sqrt ((H r).im * (H t).im) < g t + ε :=
      hQuot.eventually (gt_mem_nhds (hSpeed.trans_lt (lt_add_of_pos_right _ hε)))
    filter_upwards [hNear,hUpper,eventually_mem_nhdsWithin] with r hr hbound hrt
    have hrt' : t < r := hrt
    let u := UpperHalfPlane.ofComplex (H r)
    let v := UpperHalfPlane.ofComplex (H t)
    have hLiftR := hLift r hr
    have hLiftT := hLift t hMem
    have hu : (u : ℂ) = H r :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hLiftR.1)
    have hv : (v : ℂ) = H t :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hLiftT.1)
    have hNormSlope : ‖slope H t r‖ = ‖H r - H t‖ / (r - t) := by
      rw [slope_def_module, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hrt').le)]
      ring
    calc
      _ ≤ dist u v := by
        rw [hLiftR.2,hLiftT.2]
        exact OrbitSurface.dist_projection_le G u v
      _ ≤ ‖H r - H t‖ / Real.sqrt ((H r).im * (H t).im) := by
        have hh := UpperHalfPlane.dist_le_dist_coe_div_sqrt u v
        change dist u v ≤ dist (u : ℂ) (v : ℂ) /
          Real.sqrt ((u : ℂ).im * (v : ℂ).im) at hh
        simpa only [hu,hv,dist_eq_norm] using hh
      _ = (‖slope H t r‖ / Real.sqrt ((H r).im * (H t).im)) * (r - t) := by
        rw [hNormSlope]
        field_simp [sub_ne_zero.mpr hrt'.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hbound.le (sub_pos.mpr hrt').le
  have hInt : IntegrableOn g (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (hg.intervalIntegrable _ _)
  rw [edist_dist, dist_comm]
  calc
    _ ≤ ENNReal.ofReal (∫ t in a..b, g t) := ENNReal.ofReal_le_ofReal hReal
    _ = _ := by
      rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
      exact ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (fun t => by
        dsimp [g,curveSpeed,coordinateSpeed]
        positivity))

end

/-- In the original old metric, the displacement along any exterior
segment is bounded by its actual new length. The old curve and its
complex-coordinate lifts are derived from the same given filled curve. -/
theorem exterior_old_edist_le_actual_curveSegment
    (γ : ℝ → FilledPoint C.lift.group) (hγ : IsC1Curve (actualAtlas C) γ)
    (a b : ℝ) (hab : a ≤ b)
    (hOutside : ∀ t ∈ Icc a b, ∀ j, γ t ∉ filledCapInteriorSet C j) :
    let q := (oldInclusionPartial C.lift.group).symm ∘ γ
    edist (q a) (q b) ≤ curveSegmentLength (actualWeight C) γ a b := by
  apply exterior_old_edist_le_curveSegment_of_readout C.lift.group (actualAtlas C)
    (actualWeight C) γ hγ (actual_curveSpeed_continuous C γ hγ) (pointCoefficient C)
    (oldModifiedFactor C) (fun _ _ => rfl) (oldModifiedFactor_positive C)
    (original_curve_speed_readout C γ hγ) a b hab
  intro t ht
  have hOld := out_of_actual_caps_is_old C (γ t) (hOutside t ht)
  refine ⟨hOld,?_⟩
  apply old_modified_factor_ge_one_of_outside C
  intro j
  rw [← hOld]
  exact hOutside t ht j

/-- Between two exterior times of any actual filled curve, the
original old metric displacement is bounded by its actual new length
times one uniform constant. All cap visits have already been removed. -/
theorem actual_filled_old_edist_le_new_length :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      ∀ (γ : ℝ → FilledPoint C.lift.group), IsC1Curve (actualAtlas C) γ →
        ∀ a b : ℝ, a ≤ b →
        (∀ j, γ a ∉ filledCapInteriorSet C j) → (∀ j, γ b ∉ filledCapInteriorSet C j) →
        let q := (oldInclusionPartial C.lift.group).symm ∘ γ
        edist (q a) (q b) ≤ ENNReal.ofReal C₀ * curveSegmentLength (actualWeight C) γ a b := by
  obtain ⟨C₀,hC₀,hCore⟩ := actual_filled_old_edist_le_new_length_of_exterior
  refine ⟨C₀,hC₀,?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  intro γ hγ a b hab ha hb q
  exact hCore Γ n C γ hγ a b hab ha hb (fun s t _ hst _ hOut =>
    exterior_old_edist_le_actual_curveSegment C γ hγ s t hst hOut)

/-- On the actual exterior core, original old distance is bounded
by the original filled intrinsic distance. The infimum runs over all
filled paths, including arbitrary visits to the added caps. -/
theorem actual_old_core_dist_le_filled_distance :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      ∀ x y : OrbitSurface C.lift.group,
        (∀ j, oldPoint C.lift.group x ∉ filledCapInteriorSet C j) →
        (∀ j, oldPoint C.lift.group y ∉ filledCapInteriorSet C j) →
        edist x y ≤ ENNReal.ofReal C₀ * intrinsicEDist (actualWeight C)
          (oldPoint C.lift.group x) (oldPoint C.lift.group y) := by
  obtain ⟨C₀,hC₀,hPath⟩ := actual_filled_old_edist_le_new_length
  refine ⟨C₀,hC₀,?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  intro x y hx hy
  simp only [intrinsicEDist,
    ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hC₀).ne' ENNReal.ofReal_ne_top,
    le_iInf_iff]
  intro γ hγ h0 h1
  have hOld := hPath Γ n C γ hγ 0 1 zero_le_one
    (fun j => by rw [h0]; exact hx j) (fun j => by rw [h1]; exact hy j)
  simpa only [Function.comp_apply,h0,h1,oldPartial_symm_oldPoint,curveSegmentLength,
    curveLength] using hOld

end WP.V5.Spectral.CuspDisk
