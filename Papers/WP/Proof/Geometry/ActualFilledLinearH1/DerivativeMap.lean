import Papers.WP.Proof.Geometry.ActualFilledLinearH1.Mask

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledLinearH1
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledLocalH1 WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Task2.CriticalMoving Set
open scoped UpperHalfPlane MatrixGroups
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

lemma preferred_function_add (p:FilledPoint C.lift.group) (f g:OrbitSurface C.lift.group→ℂ) :
    preferredFunction C p (f+g)=preferredFunction C p f+preferredFunction C p g := by
  funext v
  unfold preferredFunction
  rw [extension_add]
  rfl

lemma preferred_function_smul (p:FilledPoint C.lift.group) (a:ℝ) (f:OrbitSurface C.lift.group→ℂ) :
    preferredFunction C p (a • f)=a • preferredFunction C p f := by
  funext v
  unfold preferredFunction
  rw [extension_smul]
  rfl

lemma maskedDerivative_add (p:FilledPoint C.lift.group) (f g:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
    (hg:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group g) UpperHalfPlane.upperHalfPlaneSet)
    (d v:Plane) :
    maskedDerivative C p (f+g) d v=maskedDerivative C p f d v+maskedDerivative C p g d v := by
  classical
  by_cases hv:v∈preferredDomain C p ∧ v≠0
  · simp only [maskedDerivative,ite_eq_left hv]
    rw [preferred_function_add,fderiv_add (preferred_differentiable_safe C p f hf v hv)
      (preferred_differentiable_safe C p g hg v hv),add_apply,Complex.add_re]
  · simp only [maskedDerivative,ite_eq_right hv,add_zero]

lemma maskedDerivative_smul (p:FilledPoint C.lift.group) (a:ℝ) (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
    (d v:Plane) :
    maskedDerivative C p (a • f) d v=a • maskedDerivative C p f d v := by
  classical
  by_cases hv:v∈preferredDomain C p ∧ v≠0
  · simp only [maskedDerivative,ite_eq_left hv]
    rw [preferred_function_smul,fderiv_const_smul (preferred_differentiable_safe C p f hf v hv),
      smul_apply,Complex.smul_re]
  · simp only [maskedDerivative,ite_eq_right hv,smul_zero]

/-- A genuinely LINEAR actual derivative representative on any original
C1 source subspace. The fixed center mask removes the false inference
that totalized Frechet derivatives at arbitrary nonsmooth centers add.
No finite-dimensionality, orthogonality or Rayleigh conclusion is assumed. -/
def derivativeMap (T:Submodule ℝ (OrbitSurface C.lift.group→ℂ))
    (hT:∀f:T,ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f.val) UpperHalfPlane.upperHalfPlaneSet)
    (d:Plane) : T→ₗ[ℝ](ℕ→Plane→ℝ) where
  toFun f i v:=maskedDerivative C (chartBase C i) f.val d v
  map_add' f g:=by
    funext i v
    exact maskedDerivative_add C (chartBase C i) f.val g.val (hT f) (hT g) d v
  map_smul' a f:=by
    funext i v
    exact maskedDerivative_smul C (chartBase C i) a f.val (hT f) d v
end WP.V5.Spectral.FilledLinearH1
