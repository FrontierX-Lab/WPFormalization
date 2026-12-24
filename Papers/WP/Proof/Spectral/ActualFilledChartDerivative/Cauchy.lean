import Papers.WP.Proof.Spectral.ActualFilledChartDerivative.Bounds

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ChartDerivativeCauchy
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledChartControl WP.V5.Spectral.ActualFormAlgebra
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

def derivativeField (f:ActualPDE.Surface C.lift.group→ℂ)(i:ℕ)(d z:ℂ):ℂ:=
 fderiv ℝ (fun w:ℂ=>extendFunction C f (((actualAtlas C).chart i).symm w)) z d

lemma derivativeField_memLp
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (f:ActualPDE.Surface C.lift.group→ℂ)
 (hf:ActualPDE.IsSmoothSquareIntegrable C.lift.group f)
 (hE:WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.2.toLp f)<⊤)
 (i:ℕ)(d:ℂ)(hd:d=1 ∨ d=Complex.I):
 MemLp (derivativeField C f i d) 2 (volume.restrict ((actualAtlas C).chart i).target):=by
 have hOld:(∫⁻q,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f
   (hf.1.of_le (by simp)) q) ∂OrbitSurface.area C.lift.group)<⊤:=by
   rw [←actual_smooth_closed_energy_eq_surface_integral C.lift.group hG f hf]
   exact hE
 have h:=actual_chart_derivatives_memLp C f (hf.1.of_le (by simp)) hOld i
 rcases hd with rfl|rfl
 · exact h.1
 · exact h.2

private lemma sqrt_square (x:ℝ≥0∞): (x^2)^(1/2:ℝ)=x:=by
 rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
 norm_num

/-- The actual full-chart derivative L2 classes form a Cauchy sequence,
from the actual original form approximation. Both indices are controlled
simultaneously; no gradient-convergence or completion field is supplied. -/
theorem actual_chart_derivative_L2_cauchy
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (F:ℕ→ActualPDE.Surface C.lift.group→ℂ)
 (hF:∀j,ActualPDE.IsSmoothSquareIntegrable C.lift.group (F j))
 (hE:∀j,WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG ((hF j).2.toLp (F j))<⊤)
 (u:ActualOperator.H C.lift.group)
 (hError:Tendsto (fun j=>WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG
   (u-(hF j).2.toLp (F j))) atTop (nhds 0))
 (i:ℕ)(d:ℂ)(hd:d=1 ∨ d=Complex.I):
 CauchySeq (fun j=>(derivativeField_memLp C hG (F j) (hF j) (hE j) i d hd).toLp
   (derivativeField C (F j) i d)):=by
 let L:ℕ→Lp ℂ 2 (volume.restrict ((actualAtlas C).chart i).target):=fun j=>
   (derivativeField_memLp C hG (F j) (hF j) (hE j) i d hd).toLp (derivativeField C (F j) i d)
 have hq:=actual_energy_difference_tendsto_zero C.lift.group hG
   (fun j=>(hF j).2.toLp (F j)) u hError
 have hbound (ij:ℕ×ℕ):(edist (L ij.1) (L ij.2))^2≤
   WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG
     ((hF ij.1).2.toLp (F ij.1)-(hF ij.2).2.toLp (F ij.2)):=by
   dsimp only [L]
   rw [Lp.edist_toLp_toLp]
   exact chart_derivative_eLpNorm_difference_sq_le C hG
     (F ij.1) (F ij.2) (hF ij.1) (hF ij.2) i d hd
 have hs:Tendsto (fun ij:ℕ×ℕ=>(edist (L ij.1) (L ij.2))^2)
   (atTop ×ˢ atTop) (nhds 0):=by
   apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq
   · exact Eventually.of_forall fun _=>bot_le
   · exact Eventually.of_forall hbound
 have hr:Tendsto (fun ij:ℕ×ℕ=>edist (L ij.1) (L ij.2))
   (atTop ×ˢ atTop) (nhds 0):=by
   convert hs.ennrpow_const (1/2:ℝ) using 1
   · funext ij
     exact (sqrt_square _).symm
   · norm_num
 have ht:= (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞)≠⊤)).comp hr
 apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
 rw [←prod_atTop_atTop_eq]
 simpa only [Function.comp_def,←dist_edist,ENNReal.toReal_zero] using ht

/-- Completeness gives a GENUINE actual full-chart L2 derivative limit
for this original form approximation. This is an output, not a wanted
limit hypothesis or replacement coordinate object. -/
theorem exists_actual_chart_derivative_L2_limit
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (F:ℕ→ActualPDE.Surface C.lift.group→ℂ)
 (hF:∀j,ActualPDE.IsSmoothSquareIntegrable C.lift.group (F j))
 (hE:∀j,WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG ((hF j).2.toLp (F j))<⊤)
 (u:ActualOperator.H C.lift.group)
 (hError:Tendsto (fun j=>WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG
   (u-(hF j).2.toLp (F j))) atTop (nhds 0))
 (i:ℕ)(d:ℂ)(hd:d=1 ∨ d=Complex.I):
 ∃V:Lp ℂ 2 (volume.restrict ((actualAtlas C).chart i).target),
 Tendsto (fun j=>(derivativeField_memLp C hG (F j) (hF j) (hE j) i d hd).toLp
   (derivativeField C (F j) i d)) atTop (nhds V):=
 cauchySeq_tendsto_of_complete (actual_chart_derivative_L2_cauchy C hG F hF hE u hError i d hd)

/-- SAME genuine L2 derivative limit in raw representative notation.
The TYPE reads only computed derivativeField/eLpNorm/MemLp and contains
no ordinary-dependent proof used to select an Lp representative. -/
theorem exists_actual_chart_raw_derivative_limit
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (F:ℕ→ActualPDE.Surface C.lift.group→ℂ)
 (hF:∀j,ActualPDE.IsSmoothSquareIntegrable C.lift.group (F j))
 (hE:∀j,WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG ((hF j).2.toLp (F j))<⊤)
 (u:ActualOperator.H C.lift.group)
 (hError:Tendsto (fun j=>WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG
   (u-(hF j).2.toLp (F j))) atTop (nhds 0))
 (i:ℕ)(d:ℂ)(hd:d=1 ∨ d=Complex.I):
 ∃g:ℂ→ℂ,MemLp g 2 (volume.restrict ((actualAtlas C).chart i).target) ∧
   Tendsto (fun j=>eLpNorm (derivativeField C (F j) i d-g)
     2 (volume.restrict ((actualAtlas C).chart i).target)) atTop (nhds 0):=by
 obtain ⟨V,hV⟩:=exists_actual_chart_derivative_L2_limit C hG F hF hE u hError i d hd
 refine ⟨V,Lp.memLp V,?_⟩
 have ht:=tendsto_iff_edist_tendsto_0.mp hV
 have hVV:(Lp.memLp V).toLp (V:ℂ→ℂ)=V:=Lp.toLp_coeFn V (Lp.memLp V)
 rw [←hVV] at ht
 simpa only [Lp.edist_toLp_toLp] using ht

end WP.V5.Spectral.ChartDerivativeCauchy
