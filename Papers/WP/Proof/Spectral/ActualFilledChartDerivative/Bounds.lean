import Papers.WP.Proof.Spectral.ActualFilledChartDerivative.Difference
import Papers.WP.Proof.Spectral.ActualFormAlgebra.Triangle
import Papers.WP.Proof.Geometry.ActualFiniteNeckDirichlet.ClosedGraphNeckEnergy

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ChartDerivativeCauchy
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

/-- SAME raw chart-derivative L2 difference is controlled by the actual
original closed form of the SAME raw difference; the factor stays1. -/
theorem chart_derivative_eLpNorm_difference_sq_le
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (f g:ActualPDE.Surface C.lift.group→ℂ)
 (hf:ActualPDE.IsSmoothSquareIntegrable C.lift.group f)
 (hg:ActualPDE.IsSmoothSquareIntegrable C.lift.group g)
 (i:ℕ)(d:ℂ)(hd:d=1 ∨ d=Complex.I):
 (eLpNorm (fun z=>
   fderiv ℝ (fun w:ℂ=>extendFunction C f (((actualAtlas C).chart i).symm w)) z d-
   fderiv ℝ (fun w:ℂ=>extendFunction C g (((actualAtlas C).chart i).symm w)) z d)
   2 (volume.restrict ((actualAtlas C).chart i).target))^2 ≤
   WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.2.toLp f-hg.2.toLp g):=by
 have hfg:ActualPDE.IsSmoothSquareIntegrable C.lift.group (f-g):=by
   refine ⟨?_,hf.2.sub hg.2⟩
   rw [original_lift_sub]
   exact hf.1.sub hg.1
 have hm:AEStronglyMeasurable (fun z=>
   fderiv ℝ (fun w:ℂ=>extendFunction C f (((actualAtlas C).chart i).symm w)) z d-
   fderiv ℝ (fun w:ℂ=>extendFunction C g (((actualAtlas C).chart i).symm w)) z d)
   (volume.restrict ((actualAtlas C).chart i).target):=
   ((measurable_fderiv_apply_const ℝ
   (fun w:ℂ=>extendFunction C f (((actualAtlas C).chart i).symm w)) d).sub
   (measurable_fderiv_apply_const ℝ
     (fun w:ℂ=>extendFunction C g (((actualAtlas C).chart i).symm w)) d)).aestronglyMeasurable
 have hp:=eLpNorm_nnreal_pow_eq_lintegral (p:=(2:NNReal))
   (by norm_num) hm
 have hmass:=original_chart_derivative_difference_mass_le C f g
   (hf.1.of_le (by simp)) (hg.1.of_le (by simp)) i d hd
 rw [←actual_smooth_closed_energy_eq_surface_integral C.lift.group hG (f-g) hfg,
   MemLp.toLp_sub hf.2 hg.2] at hmass
 have he:(eLpNorm (fun z=>
   fderiv ℝ (fun w:ℂ=>extendFunction C f (((actualAtlas C).chart i).symm w)) z d-
   fderiv ℝ (fun w:ℂ=>extendFunction C g (((actualAtlas C).chart i).symm w)) z d)
   2 (volume.restrict ((actualAtlas C).chart i).target))^2=
   ∫⁻z in ((actualAtlas C).chart i).target,ENNReal.ofReal
     (‖fderiv ℝ (fun w:ℂ=>extendFunction C f (((actualAtlas C).chart i).symm w)) z d-
       fderiv ℝ (fun w:ℂ=>extendFunction C g (((actualAtlas C).chart i).symm w)) z d‖^2):=by
   simpa [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using hp
 rw [he]
 exact hmass

end WP.V5.Spectral.ChartDerivativeCauchy
