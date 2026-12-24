import Papers.WP.Proof.Geometry.ActualCuspDisk.BoundaryArc
import Papers.WP.Proof.Geometry.ActualCuspCutoff.NeighborhoodDisk
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.PathComparison.CurveReadout
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.CurveBuffer

/-! The N.2 arc is a genuine C¹ boundary path in the original filled
surface, with the same length as in the literal fixed disk. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology Interval ContDiff

namespace WP.V5.Spectral.CuspDisk
open WP.V5.Local WP.V5.Local.WPSource WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.FilledCapWeight WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.UniformInjectivityPath WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.MetricConstruction

private theorem chart_unit_disk_path_length
    {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n) :
    letI := C.discrete
    letI := C.free
    ∀ c (γ : ℝ → ℂ), ContDiff ℝ 1 γ →
      (∀ t, ‖(capRadius : ℂ) * γ t‖ < fillRadius) →
      let p := newPoint C.lift.group c
      let α (t : ℝ) := (capRadius : ℂ) * γ t
      IsC1Curve (actualAtlas C) ((chartAt ℂ p).symm ∘ α) ∧
        curveLength (actualWeight C) ((chartAt ℂ p).symm ∘ α) =
          diskCurveLength capCircumference γ := by
  let := C.discrete
  let := C.free
  intro c γ hγ hChart p α
  have hα : ContDiff ℝ 1 α := contDiff_const.mul hγ
  have hTarget (t : ℝ) : α t ∈ (chartAt ℂ p).target := by
    change α t ∈ (centerFilledChart C.lift.group c).target
    rw [centerFilledChart_target]
    exact hChart t
  refine ⟨original_chart_curve_c1 C p α hα hTarget, ?_⟩
  rw [original_chart_curve_length C p α hα hTarget]
  unfold diskCurveLength
  have hInterval : (volume : Measure ℝ).restrict (Icc 0 1) = volume.restrict (Ioc 0 1) := by
    apply Measure.restrict_congr_set
    have hNonzero : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
    filter_upwards [hNonzero] with t ht
    apply propext
    simp [le_iff_lt_or_eq, Ne.symm ht]
  rw [hInterval]
  apply lintegral_congr
  intro t
  have hCoefficient : pointCoefficient C p (α t) =
      diskFactor capCircumference (γ t) / capRadius ^ 2 := by
    change centerWeight ((capRadius : ℂ) * γ t) = _
    simpa only [mul_one] using
      centerWeight_scaled_rotation (1 : ℂ) (norm_one) (γ t)
  have hScaleDeriv : deriv α t = (capRadius : ℂ) * deriv γ t :=
    ((hγ.differentiable (by norm_num) t).hasDerivAt.const_mul (capRadius : ℂ)).deriv
  rw [hCoefficient, fderiv_apply_one_eq_deriv, hScaleDeriv, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg capRadius_positive.le,
    Real.sqrt_div (diskFactor_positive capCircumference_pos _).le,
    Real.sqrt_sq capRadius_positive.le, div_mul_eq_mul_div]
  congr 1
  field_simp [capRadius_positive.ne']

/-- The arc given by the fixed-disk comparison lies on the actual
horocycle in each filled source cusp and has the original path length. -/
theorem actual_fixed_cap_boundary_arc_length_le_intrinsic :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      ∀ c (x y : ℂ), ‖x‖ = 1 → ‖y‖ = 1 →
        let p := newPoint C.lift.group c
        ∃ γ : ℝ → FilledPoint C.lift.group, IsC1Curve (actualAtlas C) γ ∧
          γ 0 = (chartAt ℂ p).symm ((capRadius : ℂ) * x) ∧
          γ 1 = (chartAt ℂ p).symm ((capRadius : ℂ) * y) ∧
          (∀ t, ‖chartAt ℂ p (γ t)‖ = capRadius) ∧
          curveLength (actualWeight C) γ ≤
            ENNReal.ofReal C₀ * diskIntrinsicEDist capCircumference x y := by
  obtain ⟨C₀, hC₀, hArcs⟩ := fixed_disk_boundary_arc_length_le_intrinsic capCircumference_pos
  refine ⟨C₀, hC₀, ?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  intro c x y hx hy p
  obtain ⟨α, hα, h0, h1, hNorm, hBound⟩ := hArcs x y hx hy
  let γ := (chartAt ℂ p).symm ∘ fun t => (capRadius : ℂ) * α t
  have hRadius (t : ℝ) : ‖(capRadius : ℂ) * α t‖ = capRadius := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg capRadius_positive.le, hNorm, mul_one]
  have hCap : capRadius < fillRadius :=
    cuspDiskRadius_strictMono WP.V5.Spectral.CuspAngularNorm.normInnerCut_pos
      WP.V5.Spectral.PlanarCutoffs.normInnerCut_lt_fillCut
  have hChart (t : ℝ) : ‖(capRadius : ℂ) * α t‖ < fillRadius := (hRadius t).trans_lt hCap
  obtain ⟨hγ, hLength⟩ := chart_unit_disk_path_length C c α hα hChart
  refine ⟨γ,hγ,by simp [γ,h0],by simp [γ,h1],?_,hLength.trans_le hBound⟩
  intro t
  have hTarget : (capRadius : ℂ) * α t ∈ (chartAt ℂ p).target := by
    change (capRadius : ℂ) * α t ∈ (centerFilledChart C.lift.group c).target
    rw [centerFilledChart_target]
    exact hChart t
  change ‖chartAt ℂ p ((chartAt ℂ p).symm ((capRadius : ℂ) * α t))‖ = capRadius
  rw [(chartAt ℂ p).right_inv hTarget, hRadius]

/-- A path contained in one actual cap admits a boundary replacement
with the same endpoints and the uniform length factor of N.2. -/
theorem actual_fixed_cap_excursion_replacement :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      ∀ c (ζ : ℝ → ℂ), ContDiff ℝ 1 ζ →
        (∀ t, ‖(capRadius : ℂ) * ζ t‖ < fillRadius) →
        (∀ t ∈ Icc (0 : ℝ) 1, ‖ζ t‖ ≤ 1) →
        ‖ζ 0‖ = 1 → ‖ζ 1‖ = 1 →
        let p := newPoint C.lift.group c
        let original := (chartAt ℂ p).symm ∘ fun t => (capRadius : ℂ) * ζ t
        ∃ γ : ℝ → FilledPoint C.lift.group, IsC1Curve (actualAtlas C) γ ∧
          γ 0 = original 0 ∧ γ 1 = original 1 ∧ (∀ t, ‖chartAt ℂ p (γ t)‖ = capRadius) ∧
          curveLength (actualWeight C) γ ≤ ENNReal.ofReal C₀ * curveLength (actualWeight C) original := by
  obtain ⟨C₀, hC₀, hArcs⟩ := actual_fixed_cap_boundary_arc_length_le_intrinsic
  refine ⟨C₀, hC₀, ?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  intro c ζ hζ hChart hDisk h0 h1 p original
  obtain ⟨γ,hγ,hγ0,hγ1,hCircle,hBound⟩ := hArcs Γ n C c (ζ 0) (ζ 1) h0 h1
  refine ⟨γ,hγ,hγ0,hγ1,hCircle,hBound.trans ?_⟩
  have hD : diskIntrinsicEDist capCircumference (ζ 0) (ζ 1) ≤
      diskCurveLength capCircumference ζ := by
    unfold diskIntrinsicEDist
    exact iInf_le_of_le ζ (iInf_le_of_le hζ (iInf_le_of_le rfl
      (iInf_le_of_le rfl (iInf_le_of_le hDisk le_rfl))))
  rw [(chart_unit_disk_path_length C c ζ hζ hChart).2]
  gcongr

/-- An arbitrary actual path segment inside one cap can be replaced
by a boundary arc with the same endpoints and the fixed length factor.
No globally defined disk chart for the original curve is required. -/
theorem actual_fixed_cap_curve_segment_replacement :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      ∀ c (γ : ℝ → FilledPoint C.lift.group), IsC1Curve (actualAtlas C) γ →
        ∀ a b : ℝ, a ≤ b →
        let p := newPoint C.lift.group c
        (∀ t ∈ Icc a b, γ t ∈ (chartAt ℂ p).source ∧ ‖chartAt ℂ p (γ t)‖ ≤ capRadius) →
        ‖chartAt ℂ p (γ a)‖ = capRadius → ‖chartAt ℂ p (γ b)‖ = capRadius →
        ∃ β : ℝ → FilledPoint C.lift.group, IsC1Curve (actualAtlas C) β ∧
          β 0 = γ a ∧ β 1 = γ b ∧ (∀ t, ‖chartAt ℂ p (β t)‖ = capRadius) ∧
          curveLength (actualWeight C) β ≤ ENNReal.ofReal C₀ *
            curveSegmentLength (actualWeight C) γ a b := by
  obtain ⟨m, M, hm, hM, hBounds⟩ := fixed_disk_uniform_bounds capCircumference_pos
  let C₀ := Real.sqrt M * (Real.pi / 2) / Real.sqrt m
  refine ⟨C₀, by positivity, ?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  intro c γ hγ a b hab p hIn hA hB
  let H : ℝ → ℂ := (chartAt ℂ p) ∘ γ
  let z (t : ℝ) := H t / (capRadius : ℂ)
  have hR0 : (capRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr capRadius_positive.ne'
  have hScaled (t : ℝ) : ‖z t‖ = ‖H t‖ / capRadius := by
    unfold z
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg capRadius_positive.le]
  have hDisk (t : ℝ) (ht : t ∈ Icc a b) : ‖z t‖ ≤ 1 := by
    rw [hScaled, div_le_iff₀ capRadius_positive, one_mul]
    exact (hIn t ht).2
  have ha : ‖z a‖ = 1 := by rw [hScaled, show ‖H a‖ = capRadius from hA, div_self capRadius_positive.ne']
  have hb : ‖z b‖ = 1 := by rw [hScaled, show ‖H b‖ = capRadius from hB, div_self capRadius_positive.ne']
  have hRead (t : ℝ) (ht : t ∈ Icc a b) :=
    original_curve_speed_readout C γ hγ p t (hIn t ht).1
  have hSmooth (t : ℝ) (ht : t ∈ Icc a b) : ContDiffAt ℝ 1 z t :=
    (hRead t ht).1.div_const _
  have hSpeed (t : ℝ) (ht : t ∈ Icc a b) :
      curveSpeed (actualWeight C) γ t =
        Real.sqrt (diskFactor capCircumference (z t)) * ‖deriv z t‖ := by
    have hDz : deriv z t = deriv H t / (capRadius : ℂ) :=
      (((hRead t ht).1.differentiableAt (by norm_num)).hasDerivAt.div_const _).deriv
    have hCoeff : pointCoefficient C p (H t) =
        diskFactor capCircumference (z t) / capRadius ^ 2 := rfl
    change curveSpeed (actualWeight C) γ t = _
    rw [(hRead t ht).2, show chartAt ℂ p (γ t) = H t from rfl, hCoeff,
      fderiv_apply_one_eq_deriv, hDz, norm_div, Complex.norm_real,
      Real.norm_of_nonneg capRadius_positive.le,
      Real.sqrt_div (diskFactor_positive capCircumference_pos _).le,
      Real.sqrt_sq capRadius_positive.le]
    ring
  have hDerivCont : ContinuousOn (deriv z) (Icc a b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    rw [show deriv z = (fun t => fderiv ℝ z t 1) from
      funext (fun _ => fderiv_apply_one_eq_deriv.symm)]
    exact ((hSmooth t ht).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hInt : IntervalIntegrable (deriv z) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab]
  have hFTC := intervalIntegral.integral_deriv_eq_sub
    (f := z) (a := a) (b := b)
    (fun t ht => (hSmooth t (by rwa [← uIcc_of_le hab])).differentiableAt (by norm_num)) hInt
  have hChord := intervalIntegral.norm_integral_le_integral_norm
    (f := deriv z) (μ := volume) hab
  rw [hFTC] at hChord
  have hInt' : IntegrableOn (fun t => Real.sqrt m * ‖deriv z t‖) (Icc a b) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul hDerivCont.norm
  have hLower : ENNReal.ofReal (Real.sqrt m * ‖z b - z a‖) ≤
      curveSegmentLength (actualWeight C) γ a b := by
    calc
      _ ≤ ENNReal.ofReal (Real.sqrt m * ∫ t in a..b, ‖deriv z t‖) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hChord (Real.sqrt_nonneg _))
      _ = ∫⁻ t in Icc a b, ENNReal.ofReal (Real.sqrt m * ‖deriv z t‖) := by
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab,
          ← integral_Icc_eq_integral_Ioc]
        exact ofReal_integral_eq_lintegral_ofReal hInt' (ae_of_all _ fun _ => by positivity)
      _ ≤ _ := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        rw [hSpeed t ht]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (hBounds _ (hDisk t ht)).1) (norm_nonneg _))
  obtain ⟨α,hα,hα0,hα1,hNorm,hArc⟩ := fixed_disk_boundary_arc_length_le_chord capCircumference M
    (fun w hw => (hBounds w hw).2) (z a) (z b) ha hb
  let β := (chartAt ℂ p).symm ∘ fun t => (capRadius : ℂ) * α t
  have hRadius (t : ℝ) : ‖(capRadius : ℂ) * α t‖ = capRadius := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg capRadius_positive.le, hNorm, mul_one]
  have hCap : capRadius < fillRadius := cuspDiskRadius_strictMono
    WP.V5.Spectral.CuspAngularNorm.normInnerCut_pos WP.V5.Spectral.PlanarCutoffs.normInnerCut_lt_fillCut
  have hChart (t : ℝ) : ‖(capRadius : ℂ) * α t‖ < fillRadius := (hRadius t).trans_lt hCap
  obtain ⟨hβ,hLength⟩ := chart_unit_disk_path_length C c α hα hChart
  have hInv (t : ℝ) (ht : t ∈ Icc a b) :
      (chartAt ℂ p).symm ((capRadius : ℂ) * z t) = γ t := by
    have he : (capRadius : ℂ) * z t = H t := by unfold z; field_simp
    rw [he]
    exact (chartAt ℂ p).left_inv (hIn t ht).1
  refine ⟨β,hβ,?_,?_,?_,hLength.trans_le (hArc.trans ?_)⟩
  · change (chartAt ℂ p).symm ((capRadius : ℂ) * α 0) = γ a
    rw [hα0]
    exact hInv a ⟨le_rfl,hab⟩
  · change (chartAt ℂ p).symm ((capRadius : ℂ) * α 1) = γ b
    rw [hα1]
    exact hInv b ⟨hab,le_rfl⟩
  · intro t
    have ht : (capRadius : ℂ) * α t ∈ (chartAt ℂ p).target := by
      change (capRadius : ℂ) * α t ∈ (centerFilledChart C.lift.group c).target
      rw [centerFilledChart_target]
      exact hChart t
    change ‖chartAt ℂ p ((chartAt ℂ p).symm ((capRadius : ℂ) * α t))‖ = _
    rw [(chartAt ℂ p).right_inv ht,hRadius]
  · calc
      _ = ENNReal.ofReal C₀ * ENNReal.ofReal (Real.sqrt m * ‖z b - z a‖) := by
        rw [← ENNReal.ofReal_mul (show 0 ≤ C₀ by positivity)]
        congr 1
        dsimp [C₀]
        field_simp [(Real.sqrt_pos.2 hm).ne']
      _ ≤ _ := by gcongr

end WP.V5.Spectral.CuspDisk
