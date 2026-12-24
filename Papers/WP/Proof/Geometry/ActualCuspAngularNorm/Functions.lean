import Papers.WP.Proof.Geometry.ActualCuspRadialEnergy.ClosedEnergy

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspAngularNorm
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.CuspRadialEnergy
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ:Subgroup SL(2,ℝ)) (f:ActualPDE.Surface Γ→ℂ)

def physicalFunction (P:SL(2,ℝ)) (Y:ℝ) (p:ℝ×ℝ):ℂ:=
  f (OrbitSurface.projection Γ (P • physicalPoint Y p))

/-- A measurable auxiliary extension by zero, used ONLY outside the actual
positive-height coordinate domain. All physical identities below retain the
original derivative and prove agreement on that domain. -/
def positiveRadial (P:SL(2,ℝ)) (Y:ℝ) (p:ℝ×ℝ):ℂ:=
  if 0<Y+p.2 then radialDerivative Γ f P Y p else 0

lemma positiveRadial_eq (P:SL(2,ℝ)) (Y:ℝ) (p:ℝ×ℝ) (hp:0<Y+p.2):
    positiveRadial Γ f P Y p=radialDerivative Γ f P Y p:=ite_eq_left hp

lemma physicalFunction_measurable (P:SL(2,ℝ)) (Y:ℝ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) UpperHalfPlane.upperHalfPlaneSet):
    Measurable (physicalFunction Γ f P Y):=
  (actual_complex_surface_continuous Γ f hf).measurable.comp
    ((OrbitSurface.measurable_projection Γ).comp
      ((Homeomorph.smul P:ℍ≃ₜℍ).continuous.measurable.comp (physicalPoint_measurable Y)))

lemma positiveRadial_measurable (P:SL(2,ℝ)) (Y:ℝ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) UpperHalfPlane.upperHalfPlaneSet):
    Measurable (positiveRadial Γ f P Y):=by
  classical
  exact (radialDerivative_continuousOn Γ f P Y hf).measurable_piecewise
    continuousOn_const (isOpen_lt continuous_const (continuous_const.add continuous_snd)).measurableSet

end WP.V5.Spectral.CuspAngularNorm
