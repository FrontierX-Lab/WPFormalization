import Papers.WP.Proof.Geometry.ActualUniformInjectivity.ProjectionArea.Filled
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.OldProjection.CollarDistance
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.PathComparison.CollarSeam

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea WP.V5.Spectral.ModifiedArea
open WP.V5.Geometry.ConformalNormal WP.V5.Spectral.CollarGeometry WP.V5.Spectral.CollarInflation
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.ModifiedLocalModels WP.V5.Spectral.UniformInjectivity
open WP.V5.Stage1.FermiCollar Set Filter MeasureTheory Axial Axial.Classification FreeLoops
open Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal
variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance projectionCollarPieceDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance projectionCollarPieceFree : IsCancelSMul C.lift.group ℍ := C.free
local instance projectionCollarPieceMeasurable : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance projectionCollarPieceBorel : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- Original actual area of EVERY Borel subpiece of the SAME true collar
window. The seam injection, original quotient-area map and actual tensor
Jacobian are all proved for that very piece, with no chosen phase. -/
theorem actual_collar_piece_area (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c≤collarDelta) (r theta : ℝ)
    (hr : oldFermiDensity (translationLength (classDeck C.lift.group c)) r≤4*collarB)
    (S : Set ℂ) (hS : MeasurableSet S)
    (hsub : S⊆closedBall (⟨isothermalHeight (translationLength (classDeck C.lift.group c)) r,theta⟩ : ℂ)
      (collarWindowRadius collarB)) :
    let P := conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c)
    let ell := translationLength (classDeck C.lift.group c)
    areaMeasure (actualWeight C) ((oldProjection C∘frameIsothermal P ell) '' S)=
      ∫⁻z in S, ENNReal.ofReal ((isothermalInflatedDensity collarB ell z.re)^2) := by
  let P := conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c)
  let ell := translationLength (classDeck C.lift.group c)
  let g := frameIsothermal P ell
  have hell : 0<ell := translationLength_pos _ (classDeck_hyperbolic C.lift.group c)
  have hwin (z : ℂ) (hz : z∈S) := physical_collar_window collarB ell r collarB_positive hell hr theta z
    (by simpa only [mem_closedBall,dist_eq_norm] using hsub hz)
  have hmap (z : ℂ) (hz : z∈S) :
      OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex (g z))=
      actualFermiMap C.lift.group P ell (isothermalRadius ell z.re,z.im) := by
    rw [isothermal_frame_physical P ell hell.ne' z (hwin z hz).1]
    rfl
  have hbuf := physical_isothermal_window_injective C.lift.group (source_actual_area_finite C) c hc r theta hr
  have hcomp : InjOn (fun z => OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex (g z))) S := by
    intro z hz w hw he
    dsimp only at he
    rw [hmap z hz,hmap w hw] at he
    exact hbuf (hsub hz) (hsub hw) he
  have hginj : InjOn g S := by
    intro z hz w hw he
    exact hcomp hz hw (congrArg (fun v => OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex v)) he)
  have hgcont : ContinuousOn g S := fun z hz =>
    (frameIsothermal_analyticAt P ell z (hwin z hz).1).continuousAt.continuousWithinAt
  have hgS : MeasurableSet (g '' S) := hS.image_of_continuousOn_injOn hgcont hginj
  have hupper : ∀w∈g '' S, 0<w.im := by
    rintro _ ⟨z,_hz,rfl⟩
    exact frame_im_positive P ell z
  have hproj : InjOn (fun z : ℂ => OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z)) (g '' S) := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
    exact congrArg g (hcomp hz hw he)
  have harea := old_projection_image_area C (g '' S) hgS hupper hproj
  let D : ℂ→ℂ→L[ℝ]ℂ := fun z =>
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ
  have hD : ∀z∈S, HasFDerivWithinAt g (D z) S z := fun z hz =>
    (((frameIsothermal_analyticAt P ell z (hwin z hz).1).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ).hasFDerivWithinAt
  have hdet (z : ℂ) : (D z).det=‖deriv g z‖^2 := by
    simp [D,ContinuousLinearMap.det,LinearMap.det_restrictScalars,
      Algebra.norm_complex_eq,Complex.normSq_eq_norm_sq]
  have hchange := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hD hginj
    (fun w => ENNReal.ofReal (oldWeight C w))
  change areaMeasure (actualWeight C) ((oldProjection C∘g) '' S)=_
  have himage : (oldProjection C∘g) '' S=oldProjection C '' (g '' S) :=
    (image_image (oldProjection C) g S).symm
  rw [himage,harea,hchange]
  apply setLIntegral_congr_fun hS
  intro z hz
  dsimp only
  rw [hdet,abs_of_nonneg (sq_nonneg _),←ENNReal.ofReal_mul (sq_nonneg _)]
  apply congrArg ENNReal.ofReal
  rw [mul_comm]
  have hF : isothermalInflatedDensity collarB ell z.re≤6*collarB := by
    have hpos := isothermal_inflated_positive collarB ell z.re collarB_positive
    nlinarith [(hwin z hz).2.2.1,collarB_positive]
  have hfold : isothermalOldDensity ell z.re≤6*collarB :=
    (inflated_density_bounds collarB (isothermalOldDensity ell z.re) collarB_positive).2.1.trans hF
  exact actual_buffer_tensor C c hc z (hwin z hz).1 hfold
end WP.V5.Spectral.UniformInjectivityPath
