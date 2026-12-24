import Papers.WP.Proof.Geometry.ActualFilledCuspMeasure.Volume
import Papers.WP.Proof.Geometry.NormalSourceCuspFilling.Source

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FilledCuspMeasure
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.UniformCusps
open WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

/-- The concrete cusp-regularized measure is carried by the SOLE original
filled surface, with its already constructed topology and analytic structure.
No new filled carrier or arbitrary measure/specification field is introduced. -/
def filledMeasure (e:ℝ) (he:0<e):Measure (FilledPoint C.lift.group):=
  Measure.map (oldPoint C.lift.group) (regularizedMeasure C e he)

/-- Canonical measurable extension by zero at original cusp classes. It is
not asserted continuous or H1 before the genuine capacity/gluing proof. -/
def extendFunction (f:OrbitSurface C.lift.group→ℂ):FilledPoint C.lift.group→ℂ:=
  Function.extend (oldPoint C.lift.group) f (fun _=>0)

lemma extendFunction_old (f:OrbitSurface C.lift.group→ℂ) (x:OrbitSurface C.lift.group):
    extendFunction C f (oldPoint C.lift.group x)=f x:=by
  exact Function.Injective.extend_apply Sum.inl_injective f (fun _=>0) x

lemma extendFunction_measurable (f:OrbitSurface C.lift.group→ℂ) (hf:Measurable f):
    Measurable (extendFunction C f):=
  (oldPoint_isOpenEmbedding C.lift.group).measurableEmbedding.measurable_extend hf measurable_const

/-- Literal integral identity on the unchanged original part. No lost cusp
atom, changed normalization or fictitious center mass occurs. -/
theorem filledMeasure_lintegral (e:ℝ) (he:0<e) (F:FilledPoint C.lift.group→ℝ≥0∞)
    (hF:Measurable F):
    (∫⁻x,F x ∂filledMeasure C e he)=
      ∫⁻x,F (oldPoint C.lift.group x) ∂regularizedMeasure C e he:=by
  exact lintegral_map hF (continuous_oldPoint C.lift.group).measurable

end WP.V5.Spectral.FilledCuspMeasure
