import Papers.WP.Proof.Geometry.ActualUniformInjectivity.OldProjection.Calibration

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.CuspRelative
open WP.V5.Geometry.ConformalNormal Set Filter IsManifold
open scoped UpperHalfPlane MatrixGroups _root_.Topology Manifold ContDiff
variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- The actual modified upper-plane tensor is invariant under EVERY
original deck, with its true complex Jacobian, before selecting a chart. -/
lemma old_weight_deck (gamma : C.lift.group) (z : ℂ) (hz : 0<z.im) :
    oldWeight C (mobiusComplex (gamma:SL(2,ℝ)) z)*‖deriv (mobiusComplex (gamma:SL(2,ℝ))) z‖^2=
      oldWeight C z := by
  let x := UpperHalfPlane.ofComplex z
  have hx : (x:ℂ)=z := congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hz)
  have hp : OrbitSurface.projection C.lift.group
      (UpperHalfPlane.ofComplex (mobiusComplex (gamma:SL(2,ℝ)) z))=
        OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z) := by
    change OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex
      (((gamma:SL(2,ℝ)) • UpperHalfPlane.ofComplex z:ℍ):ℂ))=_
    rw [UpperHalfPlane.ofComplex_apply]
    exact OrbitSurface.projection_smul C.lift.group gamma x
  have hmetric : 1/z.im^2=(1/(mobiusComplex (gamma:SL(2,ℝ)) z).im^2)*
      ‖deriv (mobiusComplex (gamma:SL(2,ℝ))) z‖^2 := by
    have hi : x.im=z.im := congrArg Complex.im hx
    have hmi : (mobiusComplex (gamma:SL(2,ℝ)) z).im=((gamma:SL(2,ℝ)) • x).im := rfl
    have hh := mobius_hyperbolic_weight (gamma:SL(2,ℝ)) x
    rw [hx,hi,←hmi] at hh
    exact hh
  rw [oldWeight,oldWeight,hp]
  calc
    _ = oldModifiedFactor C (OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z))*
        ((1/(mobiusComplex (gamma:SL(2,ℝ)) z).im^2)*‖deriv (mobiusComplex (gamma:SL(2,ℝ))) z‖^2) := by ring
    _ = _ := by rw [←hmetric];ring

/-- Exact speed of an arbitrary ORIGINAL upstairs C1 path after actual
projection into the sole filling. No chosen local covering radius is
required: the local old chart is calibrated by its true deck germ. -/
theorem old_projection_curve_speed (alpha : ℝ→ℂ) (ha : ContDiff ℝ 1 alpha)
    (hupper : ∀t, 0<(alpha t).im) (t : ℝ) :
    curveSpeed (actualWeight C) (oldProjection C∘alpha) t=
      Real.sqrt (oldWeight C (alpha t))*‖fderiv ℝ alpha t 1‖ := by
  let x := UpperHalfPlane.ofComplex (alpha t)
  have hx : (x:ℂ)=alpha t := congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hupper t))
  let p := OrbitSurface.projection C.lift.group x
  let gamma := oldProjection C∘alpha
  let q := oldPoint C.lift.group p
  have hp : gamma t∈(chartAt ℂ q).source := oldFilledChart_mem_source C.lift.group p
  obtain ⟨delta,hgerm⟩ := oldChart_projection_deck_germ C.lift.group p x (mem_chart_source ℂ p)
  rw [hx] at hgerm
  have hcoord : ((chartAt ℂ q)∘gamma)=ᶠ[𝓝 t](mobiusComplex (delta:SL(2,ℝ))∘alpha) := by
    filter_upwards [ha.continuous.continuousAt.eventually hgerm] with s hs
    change oldFilledChart C.lift.group p (oldPoint C.lift.group
      (OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex (alpha s))))=_
    rw [oldFilledChart_oldPoint]
    exact hs
  have hM := UpperHalfPlane.analyticAt_smul
    (g:=Matrix.SpecialLinearGroup.mapGL ℝ (delta:SL(2,ℝ))) (by simp) x
  change AnalyticAt ℂ (mobiusComplex (delta:SL(2,ℝ))) (x:ℂ) at hM
  rw [hx] at hM
  have hD := (hM.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp t
    ((ha.differentiable (by norm_num) t).hasFDerivAt)
  have hd : DifferentiableAt ℝ ((chartAt ℂ q)∘gamma) t :=
    hD.differentiableAt.congr_of_eventuallyEq hcoord
  have hder : fderiv ℝ ((chartAt ℂ q)∘gamma) t 1=
      deriv (mobiusComplex (delta:SL(2,ℝ))) (alpha t)*fderiv ℝ alpha t 1 := by
    rw [hcoord.fderiv_eq,hD.fderiv]
    change fderiv ℝ alpha t 1*deriv (mobiusComplex (delta:SL(2,ℝ))) (alpha t)=_
    exact mul_comm _ _
  have hpoint : (chartAt ℂ q) (gamma t)=mobiusComplex (delta:SL(2,ℝ)) (alpha t) := hcoord.self_of_nhds
  have hval := old_weight_deck C delta (alpha t) (hupper t)
  have hzpos : 0<(mobiusComplex (delta:SL(2,ℝ)) (alpha t)).im := by
    change 0<((delta:SL(2,ℝ)) • x).im
    exact UpperHalfPlane.im_pos _
  have hsqrt : Real.sqrt (oldWeight C (mobiusComplex (delta:SL(2,ℝ)) (alpha t)))*
      ‖deriv (mobiusComplex (delta:SL(2,ℝ))) (alpha t)‖=Real.sqrt (oldWeight C (alpha t)) := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt (oldWeight_positive C _ hzpos).le,
      Real.sq_sqrt (oldWeight_positive C _ (hupper t)).le]
    exact hval
  rw [curve_speed_at_original_chart C gamma t q
    (old_projection_curve_c1 C alpha ha hupper).1.continuousAt hp hd,hpoint]
  change Real.sqrt (oldWeight C _)*‖fderiv ℝ ((chartAt ℂ q)∘gamma) t 1‖=_
  rw [hder,norm_mul,←mul_assoc,hsqrt]
end WP.V5.Spectral.UniformInjectivityPath
