import Papers.WP.Proof.Geometry.ActualFilledGradient.Atlas

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledGradient
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledCuspMeasure
open WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.CuspRelative
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving Set Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

lemma original_old_function_equals_lift (f:OrbitSurface C.lift.group→ℂ)
    (p:OrbitSurface C.lift.group) (z:ℂ) (hz:0<z.im) :
    extendFunction C f ((oldFilledChart C.lift.group p).symm z)=ActualPDE.zeroExtendedLift C.lift.group f z := by
  rw [oldFilledChart_symm_apply,extendFunction_old,oldChart_inverse]
  unfold ActualPDE.zeroExtendedLift
  rw [dite_eq_left hz,UpperHalfPlane.ofComplex_apply_of_im_pos hz]

lemma original_old_function_germ (f:OrbitSurface C.lift.group→ℂ)
    (p:OrbitSurface C.lift.group) (z:ℂ) (hz:0<z.im) :
    (fun w:ℂ=>extendFunction C f ((oldFilledChart C.lift.group p).symm w)) =ᶠ[𝓝 z]
      ActualPDE.zeroExtendedLift C.lift.group f := by
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  exact original_old_function_equals_lift C f p w hw

lemma original_old_function_differentiable (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
    (p:OrbitSurface C.lift.group) (z:ℂ) (hz:0<z.im) :
    DifferentiableAt ℝ (fun w:ℂ=>extendFunction C f ((oldFilledChart C.lift.group p).symm w)) z := by
  have h := (hf.differentiableOn (by norm_num)).differentiableAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
  exact h.congr_of_eventuallyEq (original_old_function_germ C f p z hz)

/-- The actual coefficient-normalized Dirichlet density in every old
preferred chart is exactly the OLD quotient gradient divided by the true
old modified factor, with the original imaginary-height powers retained. -/
theorem actual_old_chart_density (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
    (p:OrbitSurface C.lift.group) (z:ℂ) (hz:z∈(chartAt ℂ p).target) :
    euclideanEnergy (fun w:ℂ=>extendFunction C f ((oldFilledChart C.lift.group p).symm w)) z/oldWeight C z =
      complexSurfaceGradientDensity C.lift.group f hf ((chartAt ℂ p).symm z)/
        oldModifiedFactor C ((chartAt ℂ p).symm z) := by
  have him := oldChart_target_im C.lift.group p z hz
  have hE : euclideanEnergy (fun w:ℂ=>extendFunction C f ((oldFilledChart C.lift.group p).symm w)) z =
      euclideanEnergy (ActualPDE.zeroExtendedLift C.lift.group f) z := by
    unfold euclideanEnergy
    rw [(original_old_function_germ C f p z him).fderiv_eq]
  have hx : (UpperHalfPlane.ofComplex z:ℂ)=z :=
    congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos him)
  have hD := complexSurfaceGradientDensity_projection C.lift.group f hf (UpperHalfPlane.ofComplex z)
  rw [hx] at hD
  have hi : (UpperHalfPlane.ofComplex z).im=z.im := congrArg Complex.im hx
  rw [hi] at hD
  rw [hE,oldWeight,oldChart_inverse,hD]
  unfold euclideanEnergy
  field_simp [(oldModifiedFactor_positive C _).ne',him.ne']
end WP.V5.Spectral.FilledGradient
