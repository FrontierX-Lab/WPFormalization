import Papers.WP.Proof.Spectral.ActualFilledL2Transfer.Transfer
import Papers.WP.Proof.Geometry.ActualModifiedArea.MassNorm

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory
open scoped ENNReal Topology
namespace WP.V5.Spectral.FilledL2Transfer

/-- Original unnormalized squared mass of an L2 class. -/
lemma mass_eq_ofReal_norm_sq {X:Type*}[MeasurableSpace X]
 (μ:Measure X)(u:Lp ℂ 2 μ):
 (∫⁻x,ENNReal.ofReal (‖u x‖^2) ∂μ)=ENNReal.ofReal (‖u‖^2):=by
 have hh:=eLpNorm_nnreal_pow_eq_lintegral (p:=(2:NNReal)) (f:=(u:X→ℂ))
   (by norm_num) (Lp.aestronglyMeasurable u)
 have he:(∫⁻x,ENNReal.ofReal (‖u x‖^2) ∂μ)=(eLpNorm u 2 μ)^2:=by
   simpa [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using hh.symm
 rw [he,Lp.norm_def,←ENNReal.toReal_pow,
   ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top u))]

lemma raw_mass_eq_ofReal_toLp_norm_sq {X:Type*}[MeasurableSpace X]
 (μ:Measure X)(f:X→ℂ)(hf:MemLp f 2 μ):
 (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂μ)=ENNReal.ofReal (‖hf.toLp f‖^2):=by
 rw [←mass_eq_ofReal_norm_sq μ (hf.toLp f)]
 apply lintegral_congr_ae
 filter_upwards [hf.coeFn_toLp] with x hx
 rw [hx]

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ModifiedL2
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

lemma filled_mass_eq_ofReal_transfer_norm_sq
 (f:ActualPDE.Surface C.lift.group→ℂ)
 (hf:MemLp f 2 (OrbitSurface.area C.lift.group)):
 (∫⁻x,ENNReal.ofReal (‖extendFunction C f x‖^2) ∂filledModifiedMeasure C)=
   ENNReal.ofReal (‖fillingL2Continuous C (hf.toLp f)‖^2):=by
 rw [fillingL2Continuous_toLp]
 exact raw_mass_eq_ofReal_toLp_norm_sq _ _ _

/-- The paper's ORIGINAL 9/8 estimate passes through a genuine smooth
form approximation. The approximating sequence is an explicit development
input, not a density theorem or a hidden H1 result field. -/
theorem norm_comparison_of_smooth_form_approximation
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (f:ActualPDE.Surface C.lift.group→ℂ)
 (hf:MemLp f 2 (OrbitSurface.area C.lift.group))
 (F:ℕ→ActualPDE.Surface C.lift.group→ℂ)
 (hF:∀i,ActualPDE.IsSmoothSquareIntegrable C.lift.group (F i))
 (hL2:Tendsto (fun i=>(hF i).2.toLp (F i)) atTop (nhds (hf.toLp f)))
 (hE:Tendsto (fun i=>WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG
   ((hF i).2.toLp (F i))) atTop
   (nhds (WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.toLp f)))):
 (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂OrbitSurface.area C.lift.group)≤
   9*(∫⁻x,ENNReal.ofReal (‖extendFunction C f x‖^2) ∂filledModifiedMeasure C)+
   8*WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.toLp f):=by
 have hleft:=ENNReal.tendsto_ofReal (hL2.norm.pow 2)
 have hright:=ENNReal.tendsto_ofReal ((fillingL2Continuous_tendsto C _ _ hL2).norm.pow 2)
 rw [raw_mass_eq_ofReal_toLp_norm_sq _ f hf,filled_mass_eq_ofReal_transfer_norm_sq C f hf]
 apply le_of_tendsto_of_tendsto hleft
   ((ENNReal.Tendsto.const_mul hright (by norm_num)).add
     (ENNReal.Tendsto.const_mul hE (by norm_num)))
 filter_upwards [] with i
 have hi:=actual_modified_norm_control C hG (F i) (hF i)
 rwa [raw_mass_eq_ofReal_toLp_norm_sq _ (F i) (hF i).2,
   filled_mass_eq_ofReal_transfer_norm_sq C (F i) (hF i).2] at hi

end WP.V5.Spectral.FilledL2Transfer
