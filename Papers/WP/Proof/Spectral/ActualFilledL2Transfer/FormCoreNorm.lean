import Papers.WP.Proof.Spectral.ActualFilledL2Transfer.NormLimit
import Papers.WP.Proof.Spectral.OperatorFormCore.ActualApplication
import Papers.WP.Proof.Geometry.ActualWeakGradient.CompleteWeakEnergy
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedDictionaries

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FilledL2Transfer
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.ModifiedArea
open WP.V5.Task2.CriticalMoving MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

/-- OWN passage to ALL original L2 representatives with canonical energy.
The only new development parameter is the separately UNINHABITED generic
operator/form-core candidate. No paper H1/norm assumption is added. -/
theorem actual_modified_norm_control_of_formCoreTarget
 (hcore:OperatorFormCore.NonnegativeSelfAdjointFormCoreTarget)
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (f:ActualPDE.Surface C.lift.group→ℂ)
 (hf:MemLp f 2 (OrbitSurface.area C.lift.group)):
 (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂OrbitSurface.area C.lift.group)≤
   9*(∫⁻x,ENNReal.ofReal (‖extendFunction C f x‖^2) ∂filledModifiedMeasure C)+
   8*WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.toLp f):=by
 by_cases he:WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.toLp f)<⊤
 · obtain ⟨F,hF,_hcompact,hL2,_hd,hE⟩:=
     OperatorFormCore.actual_smooth_compact_approximation_of_formCoreTarget hcore
       C.lift.group hG (hf.toLp f) he
   exact norm_comparison_of_smooth_form_approximation C hG f hf F hF hL2 hE
 · have htop:WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.toLp f)=⊤:=
     eq_top_iff.mpr (not_lt.mp he)
   simp only [htop,ENNReal.mul_top (by norm_num : (8:ℝ≥0∞)≠0),add_top,le_top]

/-- The same inequality for ANY genuine original weak gradient. The
actual ALL-L2 form dictionary and proved derivative uniqueness identify
the energy; source smoothness is absent. Full filled H1 is not asserted. -/
theorem actual_weak_gradient_norm_control_of_formCoreTarget
 (hcore:OperatorFormCore.NonnegativeSelfAdjointFormCoreTarget)
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (f:ActualPDE.Surface C.lift.group→ℂ)
 (hf:MemLp f 2 (OrbitSurface.area C.lift.group))
 (gx gy:WP.V5.Stage1.FermiCollar.ClassicalTargets.Plane→ℂ)
 (hw:WP.V5.Stage1.FermiCollar.ClassicalTargets.IsWeakGradient C.lift.group f gx gy):
 (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂OrbitSurface.area C.lift.group)≤
   9*(∫⁻x,ENNReal.ofReal (‖extendFunction C f x‖^2) ∂filledModifiedMeasure C)+
   8*WP.V5.Stage1.FermiCollar.ClassicalTargets.gradientEnergy C.lift.group gx gy:=by
 have h:=actual_modified_norm_control_of_formCoreTarget C hcore hG f hf
 rwa [WP.V5.Stage1.FermiCollar.ApprovedClassical.actual_form_dictionary C.lift.group hG f hf,
   WP.V5.Stage1.FermiCollar.weakEnergy_eq_gradientEnergy C.lift.group hw] at h

end WP.V5.Spectral.FilledL2Transfer
