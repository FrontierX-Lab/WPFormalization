import Papers.WP.Proof.Geometry.ActualUniformInjectivity.OldProjection.ProjectedLength
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.OldProjection.CollarTensor

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.Spectral.CollarGeometry WP.V5.Spectral.CollarInflation
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.ModifiedLocalModels
open WP.V5.Spectral.UniformInjectivity Set Filter MeasureTheory
open Axial Axial.Classification FreeLoops
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal
variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

lemma frame_curve_c1 (P : SL(2,ℝ)) (ell : ℝ) (beta : ℝ→ℂ) (hb : ContDiff ℝ 1 beta)
    (hs : ∀t, -(Real.pi/2)<ell*(beta t).re ∧ ell*(beta t).re<Real.pi/2) :
    ContDiff ℝ 1 (frameIsothermal P ell∘beta) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have h : ContDiffAt ℝ 1 (frameIsothermal P ell) (beta t) :=
    ((frameIsothermal_analyticAt P ell (beta t) (hs t)).contDiffAt).restrict_scalars ℝ
  exact h.comp t hb.contDiffAt

lemma frame_im_positive (P : SL(2,ℝ)) (ell : ℝ) (z : ℂ) :
    0<(frameIsothermal P ell z).im :=
  UpperHalfPlane.im_pos (P • UpperHalfPlane.ofComplex (rawIsothermalPoint ell z))

/-- Whole-source speed calibration of the actual collar model along
any genuine coordinate C1 path in the original six-b buffer. -/
theorem actual_collar_curve_speed (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c≤collarDelta) (beta : ℝ→ℂ) (hb : ContDiff ℝ 1 beta)
    (hs : ∀t, -(Real.pi/2)<translationLength (classDeck C.lift.group c)*(beta t).re ∧
      translationLength (classDeck C.lift.group c)*(beta t).re<Real.pi/2)
    (hf : ∀t, isothermalOldDensity (translationLength (classDeck C.lift.group c)) (beta t).re≤6*collarB)
    (t : ℝ) :
    let P := conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c)
    let ell := translationLength (classDeck C.lift.group c)
    curveSpeed (actualWeight C) (oldProjection C∘(frameIsothermal P ell∘beta)) t=
      isothermalInflatedDensity collarB ell (beta t).re*‖fderiv ℝ beta t 1‖ := by
  let P := conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c)
  let ell := translationLength (classDeck C.lift.group c)
  let alpha := frameIsothermal P ell∘beta
  have ha := frame_curve_c1 P ell beta hb hs
  have hupper : ∀s, 0<(alpha s).im := fun s => frame_im_positive P ell (beta s)
  have hM := (frameIsothermal_analyticAt P ell (beta t) (hs t)).differentiableAt
  have hD := (hM.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp t
    ((hb.differentiable (by norm_num) t).hasFDerivAt)
  have hder : fderiv ℝ alpha t 1=deriv (frameIsothermal P ell) (beta t)*fderiv ℝ beta t 1 := by
    rw [hD.fderiv]
    change fderiv ℝ beta t 1*deriv (frameIsothermal P ell) (beta t)=_
    exact mul_comm _ _
  have hcoef := actual_buffer_tensor C c hc (beta t) (hs t) (hf t)
  have hpos : 0 < isothermalInflatedDensity collarB ell (beta t).re :=
    isothermal_inflated_positive collarB ell (beta t).re collarB_positive
  have hsqrt : Real.sqrt (oldWeight C (alpha t))*‖deriv (frameIsothermal P ell) (beta t)‖=
      isothermalInflatedDensity collarB ell (beta t).re := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hpos.le).mp
    rw [mul_pow,Real.sq_sqrt (oldWeight_positive C _ (hupper t)).le]
    exact hcoef
  change curveSpeed (actualWeight C) (oldProjection C∘alpha) t=_
  rw [old_projection_curve_speed C alpha ha hupper t,hder,norm_mul,←mul_assoc,hsqrt]

/-- Actual SAME new distance across the uniform true collar window.
The bound is independent of ALL ell>0, angular centers and sources. -/
theorem actual_collar_window_distance (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c≤collarDelta) (r theta : ℝ)
    (hr : oldFermiDensity (translationLength (classDeck C.lift.group c)) r≤4*collarB)
    (z : ℂ) (hz : ‖z-(⟨isothermalHeight (translationLength (classDeck C.lift.group c)) r,theta⟩ : ℂ)‖≤
      collarWindowRadius collarB) :
    let P := conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c)
    let ell := translationLength (classDeck C.lift.group c)
    let z0 : ℂ := ⟨isothermalHeight ell r,theta⟩
    intrinsicEDist (actualWeight C) (oldProjection C (frameIsothermal P ell z0))
      (oldProjection C (frameIsothermal P ell z))≤ENNReal.ofReal (6*collarB*‖z-z0‖) := by
  let P := conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c)
  let ell := translationLength (classDeck C.lift.group c)
  let z0 : ℂ := ⟨isothermalHeight ell r,theta⟩
  let beta := flatSegment z0 z
  have hell : 0<ell := translationLength_pos _ (classDeck_hyperbolic C.lift.group c)
  have hwin (t : ℝ) := physical_collar_window collarB ell r collarB_positive hell hr theta (beta t)
    ((flatSegment_stays z0 z t).trans hz)
  have hF (t : ℝ) : isothermalInflatedDensity collarB ell (beta t).re≤6*collarB := by
    have hpos := isothermal_inflated_positive collarB ell (beta t).re collarB_positive
    nlinarith [(hwin t).2.2.1,collarB_positive]
  have hfold (t : ℝ) : isothermalOldDensity ell (beta t).re≤6*collarB :=
    (inflated_density_bounds collarB (isothermalOldDensity ell (beta t).re) collarB_positive).2.1.trans (hF t)
  have ha := frame_curve_c1 P ell beta (flatSegment_c1 z0 z) (fun t => (hwin t).1)
  have hc1 := old_projection_curve_c1 C (frameIsothermal P ell∘beta) ha (fun t => frame_im_positive P ell (beta t))
  have hpath := intrinsicEDist_le_curveLength (actualWeight C) hc1 rfl rfl
  change intrinsicEDist (actualWeight C) (oldProjection C (frameIsothermal P ell z0))
    (oldProjection C (frameIsothermal P ell z))≤_
  have hends : intrinsicEDist (actualWeight C) (oldProjection C (frameIsothermal P ell z0))
      (oldProjection C (frameIsothermal P ell z))≤
      curveLength (actualWeight C) (oldProjection C∘(frameIsothermal P ell∘beta)) := by
    simpa only [beta,Function.comp_apply,flatSegment_zero,flatSegment_one] using hpath
  apply hends.trans
  unfold curveLength
  rw [ENNReal.ofReal_mul (by positivity [collarB_positive] : 0≤6*collarB),←flatSegment_length z0 z,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  dsimp only
  have hspeed : curveSpeed (actualWeight C) (oldProjection C∘(frameIsothermal P ell∘beta)) t=
      isothermalInflatedDensity collarB ell (beta t).re*‖fderiv ℝ beta t 1‖ :=
    actual_collar_curve_speed C c hc beta (flatSegment_c1 z0 z) (fun s => (hwin s).1) hfold t
  rw [hspeed,
    ←ENNReal.ofReal_mul (by positivity [collarB_positive] : 0≤6*collarB)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hF t) (norm_nonneg _))
end WP.V5.Spectral.UniformInjectivityPath
