import Papers.WP.Proof.Geometry.ActualUniformInjectivity.ProjectionArea.CollarPiece

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Geometry.ConformalNormal
open WP.V5.Spectral.CollarGeometry WP.V5.Spectral.CollarInflation
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.ModifiedLocalModels WP.V5.Spectral.UniformInjectivity
open WP.V5.Stage1.FermiCollar Set Metric MeasureTheory Axial Axial.Classification FreeLoops
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance projectionCollarNoncollapseDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance projectionCollarNoncollapseFree : IsCancelSMul C.lift.group ℍ := C.free
local instance projectionCollarNoncollapseMeasurable : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance projectionCollarNoncollapseBorel : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- Actual collar noncollapse at EVERY smaller scale, including ALL
angular seams and both interfaces. Same window supplies paths, injection,
Jacobian and area. Constants have no dependence on ell or the source. -/
theorem actual_collar_intrinsic_ball_area (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c≤collarDelta) (r theta : ℝ)
    (hr : oldFermiDensity (translationLength (classDeck C.lift.group c)) r≤4*collarB)
    (s : ℝ) (hs : 0<s) (hsR : s≤collarWindowRadius collarB) :
    let P := conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c)
    let ell := translationLength (classDeck C.lift.group c)
    ENNReal.ofReal ((2*collarB)^2*(s^2*Real.pi))≤
      areaMeasure (actualWeight C) {q | intrinsicEDist (actualWeight C)
        (oldPoint C.lift.group (actualFermiMap C.lift.group P ell (r,theta))) q<ENNReal.ofReal (6*collarB*s)} := by
  let P := conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c)
  let ell := translationLength (classDeck C.lift.group c)
  let z0 : ℂ := ⟨isothermalHeight ell r,theta⟩
  let f := oldProjection C∘frameIsothermal P ell
  have hell : 0<ell := translationLength_pos _ (classDeck_hyperbolic C.lift.group c)
  have hsub : ball z0 s⊆closedBall z0 (collarWindowRadius collarB) := by
    intro z hz
    exact (show dist z z0<s from hz).le.trans hsR
  have harea := actual_collar_piece_area C c hc r theta hr (ball z0 s) isOpen_ball.measurableSet hsub
  have hcenter : f z0=oldPoint C.lift.group (actualFermiMap C.lift.group P ell (r,theta)) := by
    change oldPoint C.lift.group (OrbitSurface.projection C.lift.group
      (UpperHalfPlane.ofComplex (frameIsothermal P ell z0)))=_
    rw [isothermal_frame_physical P ell hell.ne' z0 (isothermal_height_range ell r hell.ne')]
    change oldPoint C.lift.group (OrbitSurface.projection C.lift.group
      (P • fermiPoint (isothermalRadius ell (isothermalHeight ell r)) (ell*theta)))=_
    rw [isothermal_radius_height ell r hell.ne']
    rfl
  have himage : f '' ball z0 s⊆{q | intrinsicEDist (actualWeight C)
      (oldPoint C.lift.group (actualFermiMap C.lift.group P ell (r,theta))) q<ENNReal.ofReal (6*collarB*s)} := by
    rintro _ ⟨z,hz,rfl⟩
    have hnorm : ‖z-z0‖<s := by simpa only [mem_ball,dist_eq_norm] using hz
    have hdist := actual_collar_window_distance C c hc r theta hr z (hnorm.le.trans hsR)
    change intrinsicEDist (actualWeight C) (f z0) (f z)≤ENNReal.ofReal (6*collarB*‖z-z0‖) at hdist
    rw [hcenter] at hdist
    apply hdist.trans_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by positivity [collarB_positive] : 0<6*collarB) hs)).mpr
      (mul_lt_mul_of_pos_left hnorm (by positivity [collarB_positive]))
  apply le_trans ?_ (measure_mono himage)
  change ENNReal.ofReal ((2*collarB)^2*(s^2*Real.pi))≤areaMeasure (actualWeight C) (f '' ball z0 s)
  rw [harea]
  calc
    _ = ENNReal.ofReal ((2*collarB)^2)*volume (ball z0 s) := by
      rw [Complex.volume_ball,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_mul (sq_nonneg s),
        ENNReal.ofReal_pow hs.le,←NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]
    _ = ∫⁻_z in ball z0 s, ENNReal.ofReal ((2*collarB)^2) := by
      simp only [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ _ := by
      apply setLIntegral_mono' isOpen_ball.measurableSet
      intro z hz
      apply ENNReal.ofReal_le_ofReal
      exact (physical_collar_window collarB ell r collarB_positive hell hr theta z
        (by simpa only [mem_closedBall,dist_eq_norm] using hsub hz)).2.1
end WP.V5.Spectral.UniformInjectivityPath
