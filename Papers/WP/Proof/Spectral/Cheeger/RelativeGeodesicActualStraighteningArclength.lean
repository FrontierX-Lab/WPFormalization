import Papers.WP.Proof.External.Classical.ClosedCutArclength
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicClosedLoopHausdorffLength
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicMetricSpeedIntegral
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualPoincareMetricSpeed

/-! The actual lifted axial and logarithmic-height arclength integrals
read the metric length of the original closed cut contour. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Filter Function Metric MeasureTheory Set
open scoped ContDiff ENNReal MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

private theorem complex_speed_eq_poincare_pair (q : ℝ → ℍ) (t : ℝ) (v : ℝ × ℝ)
    (h : HasDerivAt (fun s => ((q s).re,(q s).im)) v t) :
    ‖deriv (fun s => (q s : ℂ)) t‖ / (q t).im = Real.sqrt (poincareTangentNormSq (q t) v) := by
  have hc : HasDerivAt (fun s => (q s : ℂ)) (Complex.equivRealProdCLM.symm v) t := by
    have hp := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t h
    convert hp using 1
    · funext s
      apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
    · rfl
  rw [hc.deriv,Complex.norm_def,Complex.normSq_apply]
  change Real.sqrt (v.1*v.1 + v.2*v.2) / (q t).im =
    Real.sqrt ((v.1 ^ 2+v.2 ^ 2)/(q t).im ^ 2)
  rw [Real.sqrt_div (by positivity),Real.sqrt_sq (q t).im_pos.le]
  simp only [pow_two]

private theorem smooth_log_height_lift (c : LiftedCurve) :
    ContDiff ℝ 1 (fun t => (logHeightPoint (c.radial t) (c.longitudinal t) : ℂ)) :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (c.longitudinal_smooth.prodMk (Real.contDiff_exp.comp c.radial_smooth))

private theorem smooth_fermi_lift (c : LiftedCurve) (ell : ℝ) :
    ContDiff ℝ 1 (fun t => (fermiPoint (c.radial t) (ell*c.longitudinal t) : ℂ)) := by
  let r := c.radial
  let s (t : ℝ) := ell*c.longitudinal t
  have hs : ContDiff ℝ 1 s := contDiff_const.mul c.longitudinal_smooth
  change ContDiff ℝ 1 (fun t => (⟨Real.exp (s t) * Real.sinh (r t) / Real.cosh (r t),
    Real.exp (s t) / Real.cosh (r t)⟩ : ℂ))
  have hDen := Real.contDiff_cosh.comp c.radial_smooth
  have hNonzero (t : ℝ) : Real.cosh (r t) ≠ 0 := (Real.cosh_pos _).ne'
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((((Real.contDiff_exp.comp hs).mul (Real.contDiff_sinh.comp c.radial_smooth)).div hDen hNonzero).prodMk
      ((Real.contDiff_exp.comp hs).div hDen hNonzero))

private theorem initial_lift_smooth (tr : StraighteningTrace) :
    ContDiff ℝ 1 (fun t => (tr.initialPoint t : ℂ)) := by
  cases tr with
  | axial c ell _ _ => exact smooth_fermi_lift c ell
  | cusp c _ _ | contractible c _ _ _ _ => exact smooth_log_height_lift c

private theorem fermi_lift_speed (c : LiftedCurve) (ell t : ℝ) :
    let q (s : ℝ) := fermiPoint (c.radial s) (ell*c.longitudinal s)
    ‖deriv (fun s => (q s : ℂ)) t‖ / (q t).im = c.fermiSpeed ell t := by
  let q (s : ℝ) := fermiPoint (c.radial s) (ell*c.longitudinal s)
  have hr := c.radial_smooth.differentiable one_ne_zero t
  have hl := c.longitudinal_smooth.differentiable one_ne_zero t
  have h : DifferentiableAt ℝ (fermiPlane ell ∘ fun s => (c.radial s,c.longitudinal s)) t :=
    ((differentiable_fermiPlane ell) _).comp t (hr.prodMk hl)
  have hd := h.hasDerivAt
  rw [Function.comp_def,deriv_fermiPlane_path ell hr hl] at hd
  have hEq := complex_speed_eq_poincare_pair q t _ hd
  rw [fermiVelocity_metric_period_one] at hEq
  exact hEq

private theorem log_height_lift_speed (c : LiftedCurve) (t : ℝ) :
    let q (s : ℝ) := logHeightPoint (c.radial s) (c.longitudinal s)
    ‖deriv (fun s => (q s : ℂ)) t‖ / (q t).im = c.logHeightSpeed t := by
  let q (s : ℝ) := logHeightPoint (c.radial s) (c.longitudinal s)
  have hr := (c.radial_smooth.differentiable one_ne_zero t).hasDerivAt.exp
  have hl := (c.longitudinal_smooth.differentiable one_ne_zero t).hasDerivAt
  exact complex_speed_eq_poincare_pair q t _ (hl.prodMk hr)

private theorem original_speed_integral_eq_lift_speed (tr : StraighteningTrace) :
    tr.originalSpeedIntegral = ∫ t in (0 : ℝ)..1,
      ‖deriv (fun s => (tr.initialPoint s : ℂ)) t‖ / (tr.initialPoint t).im := by
  cases tr with
  | axial c ell R h =>
    change (∫ t in (0 : ℝ)..1, c.fermiSpeed ell t) = _
    exact intervalIntegral.integral_congr (fun t _ => (fermi_lift_speed c ell t).symm)
  | cusp c R h =>
    change (∫ t in (0 : ℝ)..1, c.logHeightSpeed t) = _
    exact intervalIntegral.integral_congr (fun t _ => (log_height_lift_speed c t).symm)
  | contractible c terminal hc htc h =>
    change (∫ t in (0 : ℝ)..1, c.logHeightSpeed t) = _
    exact intervalIntegral.integral_congr (fun t _ => (log_height_lift_speed c t).symm)

/-- The original arclength of a smooth simple contour agrees with both
literal Hausdorff length and its exact speed integral in the selected
upper half-plane lift. -/
theorem straighteningArclength_actual (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) : StraighteningArclength Γ C := by
  intro f hSimple _
  refine ⟨simple_closedLoop_length_eq_trace_hausdorff_one f hSimple,?_⟩
  intro tr P hProj
  let p (s : ℝ) := OrbitSurface.projection Γ (P • tr.initialPoint s)
  let g (t : ℝ) := ‖deriv (fun s => (tr.initialPoint s : ℂ)) t‖ / (tr.initialPoint t).im
  have hSmooth := initial_lift_smooth tr
  have hContPoint : Continuous tr.initialPoint :=
    UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hSmooth.continuous
  have hContP : Continuous p := (OrbitSurface.continuous_projection Γ).comp
    ((isometry_smul ℍ P).continuous.comp hContPoint)
  have hContG : Continuous g := hSmooth.continuous_deriv_one.norm.div
    (Complex.continuous_im.comp hSmooth.continuous) (fun t => (tr.initialPoint t).im_pos.ne')
  have hG (t : ℝ) : 0 ≤ g t := div_nonneg (norm_nonneg _) (tr.initialPoint t).im_pos.le
  have hSpeed (t : ℝ) (_ : t ∈ Ico (0 : ℝ) 1) := original_projected_curve_right_metric_speed Γ P
    tr.initialPoint t (hSmooth.differentiable one_ne_zero t)
  have hVar := eVariationOn_eq_integral_of_continuous_right_metric_speed p g hContP hContG hG
    (a := 0) (b := 1) zero_le_one hSpeed
  have hImage : (Subtype.val : unitInterval → ℝ) '' univ = Icc (0 : ℝ) 1 := by
    ext x
    exact ⟨fun ⟨t,_,ht⟩ => ht ▸ t.property,fun hx => ⟨⟨x,hx⟩,mem_univ _,rfl⟩⟩
  have hPull : eVariationOn (p ∘ (Subtype.val : unitInterval → ℝ)) univ = eVariationOn p (Icc 0 1) := by
    have hMono : MonotoneOn (Subtype.val : unitInterval → ℝ) univ :=
      fun _ _ _ _ h => h
    rw [eVariationOn.comp_eq_of_monotoneOn p (Subtype.val : unitInterval → ℝ) hMono,hImage]
  have he : f.length = eVariationOn (p ∘ (Subtype.val : unitInterval → ℝ)) univ := by
    change eVariationOn f.map univ = _
    unfold eVariationOn
    apply iSup_congr
    rintro ⟨n,u,hu,huMem⟩
    apply Finset.sum_congr rfl
    intro i _
    change edist ((f.map (u (i+1))).val) ((f.map (u i)).val) = edist (p (u (i+1)).val) (p (u i).val)
    dsimp only [p]
    rw [hProj,hProj]
  rw [original_speed_integral_eq_lift_speed,he,hPull,hVar,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg zero_le_one (fun t _ => hG t))]

end WP.Spectral.RelativeGeodesic
