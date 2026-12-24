import Papers.WP.Proof.Geometry.ActualFilledNormal.LocalSpeed
import Papers.WP.Proof.Geometry.ActualCuspDisk.ExteriorLength

/-! The actual local atlas and its conformal coefficients transport
a filled path's length bound to the other filled surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal Topology ContDiff Interval

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.CuspDisk WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.MeasuredGeometry

section ArbitraryArea
variable (G H : Subgroup SL(2, ℝ))
  [DiscreteTopology G] [IsCancelSMul G ℍ] [DiscreteTopology H] [IsCancelSMul H ℍ]

/-- Coordinate readout of the actual local map at the indicated point. -/
def groupFilledLocalCoordinateMap
    (e : OpenPartialHomeomorph (FilledPoint G) (FilledPoint H))
    (x : FilledPoint G) : ℂ → ℂ :=
  (chartAt ℂ (e x)) ∘ e ∘ (chartAt ℂ x).symm

/-- A chartwise local isometry transports paths in its source with the
correct length bound. The real tangent condition also permits reflection. -/
theorem group_filled_local_atlas_path_dist_le_length
    (e : OpenPartialHomeomorph (FilledPoint G) (FilledPoint H))
    (hDiff : ∀ x ∈ e.source, DifferentiableAt ℝ (groupFilledLocalCoordinateMap G H e x) (chartAt ℂ x x))
    (hTensor : ∀ x ∈ e.source, ∀ v : ℂ,
      Real.sqrt (groupPointCoefficient H (e x) (chartAt ℂ (e x) (e x))) *
          ‖fderiv ℝ (groupFilledLocalCoordinateMap G H e x) (chartAt ℂ x x) v‖ =
        Real.sqrt (groupPointCoefficient G x (chartAt ℂ x x)) * ‖v‖)
    (γ : ℝ → FilledPoint G)
    (hγ : IsC1Curve (groupActualAtlas G) γ) (hInside : MapsTo γ (Icc (0 : ℝ) 1) e.source) :
    intrinsicEDist (groupActualWeight H) (e (γ 0)) (e (γ 1)) ≤ curveLength (groupActualWeight G) γ := by
  let : MetricSpace (FilledPoint H) := groupMetric H
  rw [← groupMetric_edist H,edist_dist]
  let F : ℝ → FilledPoint H := e ∘ γ
  let g := curveSpeed (groupActualWeight G) γ
  have hg : Continuous g := group_curveSpeed_continuous G γ hγ
  have hCont : ContinuousOn F (Icc (0 : ℝ) 1) := e.continuousOn.comp hγ.1.continuousOn hInside
  have hReal : dist (F 1) (F 0) ≤ ∫ t in (0 : ℝ)..1, g t := by
    apply dist_le_integral_of_right_speed_bound F g zero_le_one hCont hg
    intro t ht ε hε
    let x := γ t
    let H₁ := (chartAt ℂ x) ∘ γ
    let H₂ := (chartAt ℂ (e x)) ∘ F
    let k := groupFilledLocalCoordinateMap G H e x
    have hx : x ∈ e.source := hInside ⟨ht.1,ht.2.le⟩
    have hXChart : γ t ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
    have hYChart : F t ∈ (chartAt ℂ (e x)).source := mem_chart_source ℂ (e x)
    have hFCont : ContinuousAt F t :=
      (e.continuousOn.continuousAt (e.open_source.mem_nhds hx)).comp hγ.1.continuousAt
    have hRead := group_curve_speed_readout G γ hγ x t hXChart
    have hH : ContDiffAt ℝ 1 H₁ t := hRead.1
    have hNear : ∀ᶠ r in 𝓝 t, γ r ∈ (chartAt ℂ x).source :=
      hγ.1.continuousAt.eventually ((chartAt ℂ x).open_source.mem_nhds hXChart)
    have hEq : H₂ =ᶠ[𝓝 t] k ∘ H₁ := by
      filter_upwards [hNear] with r hr
      change chartAt ℂ (e x) (e (γ r)) =
        chartAt ℂ (e x) (e ((chartAt ℂ x).symm (chartAt ℂ x (γ r))))
      rw [(chartAt ℂ x).left_inv hr]
    have hk := (hDiff x hx).hasFDerivAt
    have hCompose := hk.comp t (hH.differentiableAt (by norm_num)).hasFDerivAt
    have hYDiff : DifferentiableAt ℝ H₂ t := hCompose.differentiableAt.congr_of_eventuallyEq hEq
    have hYDeriv : deriv H₂ t =
        fderiv ℝ k (chartAt ℂ x x) (fderiv ℝ H₁ t 1) := by
      rw [← fderiv_apply_one_eq_deriv,hEq.fderiv_eq,hCompose.fderiv]
      rfl
    have hSpeed :
        Real.sqrt (groupPointCoefficient H (e x) (chartAt ℂ (e x) (F t))) * ‖deriv H₂ t‖ = g t := by
      rw [hYDeriv]
      exact (hTensor x hx (fderiv ℝ H₁ t 1)).trans hRead.2.symm
    have hBound := group_filled_chart_right_speed_bound H (e x) F t
      hYChart hFCont hYDiff ε hε
    change ∀ᶠ r in 𝓝[>] t,
      dist (F r) (F t) ≤
        (Real.sqrt (groupPointCoefficient H (e x) (chartAt ℂ (e x) (F t))) * ‖deriv H₂ t‖ + ε) *
          (r-t) at hBound
    rwa [hSpeed] at hBound
  have hInt : IntegrableOn g (Icc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (hg.intervalIntegrable _ _)
  rw [dist_comm]
  calc
    _ ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, g t) := ENNReal.ofReal_le_ofReal hReal
    _ = _ := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      exact ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (fun t => by
        dsimp [g,curveSpeed,coordinateSpeed]
        positivity))

/-- A holomorphic local map with the exact conformal factor relation
satisfies the real tangent metric identity used in path transport. -/
theorem group_filled_local_atlas_tangent_eq_of_holomorphic
    (e : OpenPartialHomeomorph (FilledPoint G) (FilledPoint H))
    (x : FilledPoint G)
    (hDiff : DifferentiableAt ℂ (groupFilledLocalCoordinateMap G H e x) (chartAt ℂ x x))
    (hCoeff : groupPointCoefficient G x (chartAt ℂ x x) =
      groupPointCoefficient H (e x) (chartAt ℂ (e x) (e x)) *
        ‖deriv (groupFilledLocalCoordinateMap G H e x) (chartAt ℂ x x)‖ ^ 2) :
    DifferentiableAt ℝ (groupFilledLocalCoordinateMap G H e x) (chartAt ℂ x x) ∧
    ∀ v : ℂ,
      Real.sqrt (groupPointCoefficient H (e x) (chartAt ℂ (e x) (e x))) *
          ‖fderiv ℝ (groupFilledLocalCoordinateMap G H e x) (chartAt ℂ x x) v‖ =
        Real.sqrt (groupPointCoefficient G x (chartAt ℂ x x)) * ‖v‖ := by
  let k := groupFilledLocalCoordinateMap G H e x
  let u := chartAt ℂ x x
  have hDer := hDiff.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  refine ⟨hDer.differentiableAt,fun v => ?_⟩
  have hOldPos : 0 < groupPointCoefficient G x u :=
    groupPointCoefficient_positive G x u ((chartAt ℂ x).map_source (mem_chart_source ℂ x))
  have hNewPos : 0 < groupPointCoefficient H (e x) (chartAt ℂ (e x) (e x)) :=
    groupPointCoefficient_positive H _ _ ((chartAt ℂ (e x)).map_source (mem_chart_source ℂ (e x)))
  have hRoot : Real.sqrt (groupPointCoefficient H (e x) (chartAt ℂ (e x) (e x))) * ‖deriv k u‖ =
      Real.sqrt (groupPointCoefficient G x u) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hNewPos.le,Real.sq_sqrt hOldPos.le]
    exact hCoeff.symm
  change _ * ‖fderiv ℝ k u v‖ = _
  rw [hDer.fderiv]
  change _ * ‖v * deriv k u‖ = _
  rw [mul_comm v, norm_mul, ← mul_assoc, hRoot]

end ArbitraryArea

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)

local instance firstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance firstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance secondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance secondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- Coordinate readout of the actual local map at the indicated point. -/
def filledLocalCoordinateMap
    (e : OpenPartialHomeomorph (FilledPoint C.lift.group) (FilledPoint D.lift.group))
    (x : FilledPoint C.lift.group) : ℂ → ℂ :=
  groupFilledLocalCoordinateMap C.lift.group D.lift.group e x

/-- A chartwise local isometry transports paths in its source with the
correct length bound. The real tangent condition also permits reflection. -/
theorem filled_local_atlas_path_dist_le_length
    (e : OpenPartialHomeomorph (FilledPoint C.lift.group) (FilledPoint D.lift.group))
    (hDiff : ∀ x ∈ e.source, DifferentiableAt ℝ (filledLocalCoordinateMap C D e x) (chartAt ℂ x x))
    (hTensor : ∀ x ∈ e.source, ∀ v : ℂ,
      Real.sqrt (pointCoefficient D (e x) (chartAt ℂ (e x) (e x))) *
          ‖fderiv ℝ (filledLocalCoordinateMap C D e x) (chartAt ℂ x x) v‖ =
        Real.sqrt (pointCoefficient C x (chartAt ℂ x x)) * ‖v‖)
    (o : FilledPoint D.lift.group) (γ : ℝ → FilledPoint C.lift.group)
    (hγ : IsC1Curve (actualAtlas C) γ) (hInside : MapsTo γ (Icc (0 : ℝ) 1) e.source) :
    let Y := sourcePointed D o
    letI : MetricSpace Y := Y.metric
    ENNReal.ofReal (dist (e (γ 0) : Y) (e (γ 1) : Y)) ≤ curveLength (actualWeight C) γ := by
  intro Y
  let := Y.metric
  rw [(sourceGeometry D o).metric_eq, ← group_intrinsicEDist_eq_finite D,
    ← group_curveLength_eq_finite C γ hγ]
  apply group_filled_local_atlas_path_dist_le_length C.lift.group D.lift.group e hDiff
  · simpa only [groupPointCoefficient_eq_pointCoefficient,filledLocalCoordinateMap] using hTensor
  · exact (group_isC1Curve_iff_finite C γ).mpr hγ
  · exact hInside

/-- A holomorphic local map with the exact conformal factor relation
satisfies the real tangent metric identity used in path transport. -/
theorem filled_local_atlas_tangent_eq_of_holomorphic
    (e : OpenPartialHomeomorph (FilledPoint C.lift.group) (FilledPoint D.lift.group))
    (x : FilledPoint C.lift.group)
    (hDiff : DifferentiableAt ℂ (filledLocalCoordinateMap C D e x) (chartAt ℂ x x))
    (hCoeff : pointCoefficient C x (chartAt ℂ x x) =
      pointCoefficient D (e x) (chartAt ℂ (e x) (e x)) *
        ‖deriv (filledLocalCoordinateMap C D e x) (chartAt ℂ x x)‖ ^ 2) :
    DifferentiableAt ℝ (filledLocalCoordinateMap C D e x) (chartAt ℂ x x) ∧
    ∀ v : ℂ,
      Real.sqrt (pointCoefficient D (e x) (chartAt ℂ (e x) (e x))) *
          ‖fderiv ℝ (filledLocalCoordinateMap C D e x) (chartAt ℂ x x) v‖ =
        Real.sqrt (pointCoefficient C x (chartAt ℂ x x)) * ‖v‖ := by
  have hCoeff' : groupPointCoefficient C.lift.group x (chartAt ℂ x x) =
      groupPointCoefficient D.lift.group (e x) (chartAt ℂ (e x) (e x)) *
        ‖deriv (groupFilledLocalCoordinateMap C.lift.group D.lift.group e x) (chartAt ℂ x x)‖ ^ 2 := by
    simpa only [groupPointCoefficient_eq_pointCoefficient,filledLocalCoordinateMap] using hCoeff
  simpa only [groupPointCoefficient_eq_pointCoefficient,filledLocalCoordinateMap] using
    group_filled_local_atlas_tangent_eq_of_holomorphic C.lift.group D.lift.group e x hDiff hCoeff'

end WP.V5.Spectral.ActualFilledNormal
