import Papers.WP.Proof.Spectral.ActualGeneralCuspNorm.Source
import Papers.WP.Proof.Spectral.ActualFilledChartDerivative.Cauchy
import Papers.WP.Proof.Spectral.ActualFilledChartFunction.Plane
import Papers.WP.Proof.Spectral.WeakGradientLocalL2.Closedness

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.GeneralFilledLocal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ModifiedL2
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.ChartFunctionControl
open WP.V5.Spectral.ChartDerivativeCauchy WP.V5.Spectral.FilledL2Transfer
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar.ClassicalTargets
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

/-- Actual original L2 convergence gives RAW filledL2 convergence for
the SAME original extension, so no representative-dependent limit is used. -/
theorem original_to_filled_raw_L2_tendsto
 (F:ℕ→ActualPDE.Surface C.lift.group→ℂ)(f:ActualPDE.Surface C.lift.group→ℂ)
 (hF:∀j,MemLp (F j) 2 (OrbitSurface.area C.lift.group))
 (hf:MemLp f 2 (OrbitSurface.area C.lift.group))
 (h:Tendsto (fun j=>(hF j).toLp (F j)) atTop (nhds (hf.toLp f))):
 Tendsto (fun j=>eLpNorm (extendFunction C (F j)-extendFunction C f)
   2 (filledModifiedMeasure C)) atTop (nhds 0):=by
 have ht:=fillingL2Continuous_tendsto C _ _ h
 have he (j:ℕ):fillingL2Continuous C ((hF j).toLp (F j))=
   (original_filled_memLp_modified C (F j) (hF j)).toLp (extendFunction C (F j)):=
   fillingL2Continuous_toLp C _ _
 rw [fillingL2Continuous_toLp] at ht
 simp_rw [he] at ht
 have hed:=tendsto_iff_edist_tendsto_0.mp ht
 simpa only [Lp.edist_toLp_toLp] using hed

/-- A genuine actual complex-chart derivative limit transports to the
ORIGINAL real-product plane, retaining the full original target. -/
theorem actual_plane_derivative_limit
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (F:ℕ→ActualPDE.Surface C.lift.group→ℂ)
 (hF:∀j,ActualPDE.IsSmoothSquareIntegrable C.lift.group (F j))
 (hE:∀j,WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG ((hF j).2.toLp (F j))<⊤)
 (u:ActualOperator.H C.lift.group)
 (hError:Tendsto (fun j=>WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG
   (u-(hF j).2.toLp (F j))) atTop (nhds 0))
 (i:ℕ)(d:ℂ)(hd:d=1 ∨ d=Complex.I):
 let U:=Complex.measurableEquivRealProd.symm ⁻¹' ((actualAtlas C).chart i).target
 ∃g:Plane→ℂ,Measurable g ∧MemLp g 2 ((volume:Measure Plane).restrict U) ∧
  Tendsto (fun j=>eLpNorm
    ((fun p:Plane=>derivativeField C (F j) i d (Complex.measurableEquivRealProd.symm p))-g)
    2 ((volume:Measure Plane).restrict U)) atTop (nhds 0):=by
 obtain ⟨V,hV⟩:=exists_actual_chart_derivative_L2_limit C hG F hF hE u hError i d hd
 let g:ℂ→ℂ:=V
 have hg:MemLp g 2 (volume.restrict ((actualAtlas C).chart i).target):=Lp.memLp V
 have hgm:Measurable g:=(Lp.stronglyMeasurable V).measurable
 have hlim:Tendsto (fun j=>eLpNorm (derivativeField C (F j) i d-g) 2
     (volume.restrict ((actualAtlas C).chart i).target)) atTop (nhds 0):=by
   have ht:=tendsto_iff_edist_tendsto_0.mp hV
   have hv:(Lp.memLp V).toLp (V:ℂ→ℂ)=V:=Lp.toLp_coeFn V (Lp.memLp V)
   rw [←hv] at ht
   simpa only [Lp.edist_toLp_toLp] using ht
 let U:=Complex.measurableEquivRealProd.symm ⁻¹' ((actualAtlas C).chart i).target
 let G:Plane→ℂ:=fun p=>g (Complex.measurableEquivRealProd.symm p)
 have hGM:MemLp G 2 ((volume:Measure Plane).restrict U):=
   complex_plane_preimage_memLp _ ((actualAtlas C).chart i).open_target.measurableSet g hg
 refine ⟨G,hgm.comp Complex.measurableEquivRealProd.symm.measurable,hGM,?_⟩
 have he (j:ℕ):eLpNorm
   ((fun p:Plane=>derivativeField C (F j) i d (Complex.measurableEquivRealProd.symm p))-G)
   2 ((volume:Measure Plane).restrict U)=
   eLpNorm (derivativeField C (F j) i d-g) 2
     ((volume:Measure ℂ).restrict ((actualAtlas C).chart i).target):=
   complex_plane_preimage_eLpNorm _ ((actualAtlas C).chart i).open_target.measurableSet _
     ((derivativeField_memLp C hG (F j) (hF j) (hE j) i d hd).sub hg).aestronglyMeasurable
 exact hlim.congr' (Eventually.of_forall fun j=>(he j).symm)

lemma restrict_eLpNorm_tendsto_zero {X:Type*}[MeasurableSpace X](mu:Measure X)
 (K U:Set X)(hKU:K⊆U)(F:ℕ→X→ℂ)(g:X→ℂ)
 (h:Tendsto (fun j=>eLpNorm (F j-g) 2 (mu.restrict U)) atTop (nhds 0)):
 Tendsto (fun j=>eLpNorm (F j-g) 2 (mu.restrict K)) atTop (nhds 0):=by
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
 · exact Eventually.of_forall fun _=>bot_le
 · exact Eventually.of_forall fun j=>eLpNorm_mono_measure _ (Measure.restrict_mono_set mu hKU)

end WP.V5.Spectral.GeneralFilledLocal
