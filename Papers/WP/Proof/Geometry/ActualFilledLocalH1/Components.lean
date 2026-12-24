import Papers.WP.Proof.Geometry.ActualFilledLocalH1.Preferred
import Papers.WP.Proof.Geometry.ActualFilledGradient.Energy
import Mathlib.Analysis.Calculus.FDeriv.Measurable

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledLocalH1
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledGradient WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- The actual first-chart cotangent component, normalized by the same
sqrt(weight) as the sole normal weak-H1 definition. -/
def filledComponent (f:FilledPoint C.lift.group→ℂ) (v:ℂ) (p:FilledPoint C.lift.group) : ℂ :=
  let i:=chartIndex (actualAtlas C) p
  fderiv ℝ (fun z:ℂ=>f (((actualAtlas C).chart i).symm z))
    (((actualAtlas C).chart i) p) v / (Real.sqrt (pointWeight (actualWeight C) p):ℂ)

/-- Borel measurability is proved from the original chart sources,
real Frechet derivatives and the original first-chart selector. It needs
no continuity or measurability assertion about an arbitrary input f. -/
theorem filledComponent_measurable (f:FilledPoint C.lift.group→ℂ) (v:ℂ) :
    Measurable (filledComponent C f v) := by
  classical
  let A:=actualAtlas C
  let w:=actualWeight C
  let coord:ℕ→FilledPoint C.lift.group→ℂ:=fun i=>((A.chart i).source).piecewise (A.chart i) (fun _=>0)
  let coeff:ℕ→ℂ→ℝ:=fun i=>((A.chart i).target).piecewise (w.weight i) (fun _=>1)
  have hc (i:ℕ):Measurable (coord i) :=
    (A.chart i).continuousOn.measurable_piecewise continuousOn_const (A.chart i).open_source.measurableSet
  have hw (i:ℕ):Measurable (coeff i) :=
    (w.continuous i).measurable_piecewise continuousOn_const (A.chart i).open_target.measurableSet
  let F:ℕ→FilledPoint C.lift.group→ℂ:=fun i p=>
    fderiv ℝ (fun z:ℂ=>f ((A.chart i).symm z)) (coord i p) v /
      (Real.sqrt (coeff i (coord i p)):ℂ)
  have hF (i:ℕ):Measurable (F i) := by
    exact ((measurable_fderiv_apply_const ℝ _ v).comp (hc i)).div
      (Complex.measurable_ofReal.comp (((hw i).comp (hc i)).sqrt))
  let : ∀i:ℕ, DecidablePred (A.chart i).source := fun _=>Classical.decPred _
  have hm:=Measurable.find hF (fun i=>(A.chart i).open_source.measurableSet) A.cover
  convert hm using 1
  funext p
  have hp:=chartIndex_mem A p
  have hz:((A.chart (chartIndex A p)) p)∈(A.chart (chartIndex A p)).target :=
    (A.chart _).map_source hp
  change filledComponent C f v p=F (chartIndex A p) p
  dsimp only [filledComponent,F,coord,coeff,pointWeight]
  rw [Set.piecewise_eq_of_mem _ _ _ hp,Set.piecewise_eq_of_mem _ _ _ hz]

/-- Both complex cotangents sum to the computed original tensor density,
with NO factor two or pointwise differentiability assumption. -/
theorem filled_component_energy (f:FilledPoint C.lift.group→ℂ) (p:FilledPoint C.lift.group) :
    ‖filledComponent C f 1 p‖^2+‖filledComponent C f Complex.I p‖^2=
      actualFilledDensity C f p := by
  have hw:=pointWeight_pos (actualWeight C) p
  dsimp only [filledComponent,actualFilledDensity]
  rw [norm_div,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow,div_pow,Real.sq_sqrt hw.le]
  unfold WP.V5.Spectral.CuspEuclideanArea.euclideanEnergy
  ring
end WP.V5.Spectral.FilledLocalH1
