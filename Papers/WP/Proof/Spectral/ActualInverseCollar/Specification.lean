import Papers.WP.Proof.Spectral.ActualFilledLowSpace.Count
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.Global
import Papers.WP.Proof.Spectral.ActualLowEnergyTailMean.Budget
import Papers.WP.Proof.Spectral.ClosedSurfaceLowCount.Source
import Papers.WP.Proof.Spectral.CompactPositiveMinmax.Specification

/-! Original FULL displayed inverse-collar chain. The target is an output
Proposition only; no inhabitant, sorry, axiom or paper result field is added. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.InverseCollarChain
open WP WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.ShortCollarSelection
open WP.V5.Spectral.InverseShort WP.V5.Spectral.NetLowCount WP.V5.Task2.CriticalMoving
open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- A concrete valid choice for the original uniform norm constant c0. -/
def normMassConstant : ℝ := 9
/-- The accompanying original energy error constant c1. -/
def normEnergyConstant : ℝ := 8

lemma twice_norm_mass : 2*normMassConstant=18:=by norm_num [normMassConstant]

/-- The original finite-surface displayed chain, BEFORE any averaging.
Same original quotient, SAME sole filled carrier/metric/area, all genera
and cusps, inclusive positive prefix, full residual/complex multiplicity.
Finiteness of BOTH counts is asserted before their real values are used.
The genuine original area identity supplies the genus/cusp dictionary. -/
def FullInverseCollarChainTarget : Prop :=
 ∃K t0:ℝ,0<K ∧0<t0 ∧t0<1/4 ∧t0≤1/16 ∧
 ∀(Gamma:SurfaceGroup)(n:ℕ)(C:LabelledCuspGeometry Gamma n),
  letI : DiscreteTopology C.lift.group:=C.discrete
  letI : IsCancelSMul C.lift.group ℍ:=C.free
  ∀g:ℕ,Stable g n→
   OrbitSurface.area C.lift.group univ=ENNReal.ofReal (2*Real.pi*(2*(g:ℝ)-2+(n:ℝ)))→
  ∀hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group),
  ∀root:FilledPoint C.lift.group,∀t∈Ioc (0:ℝ) t0,
   positiveEigenCount (sourcePointed C root) (sourceGeometry C root).toConformalRealization
     (2*normMassConstant*t)≠⊤ ∧
   ActualOperator.lowEnergyMeasure C.lift.group hG {e|e.val≤t}≠⊤ ∧
   (ActualOperator.lowEnergyMeasure C.lift.group hG {e|e.val≤t}).toReal≤
     ((positiveEigenCount (sourcePointed C root) (sourceGeometry C root).toConformalRealization
       (2*normMassConstant*t)).toNat:ℝ) ∧
   ((positiveEigenCount (sourcePointed C root) (sourceGeometry C root).toConformalRealization
       (2*normMassConstant*t)).toNat:ℝ)≤
     K*((g:ℝ)+(n:ℝ)+shortInverseClassSum C.lift.group
       (WP.V5.Spectral.ShortCollarSelection.source_actual_area_finite C) collarDelta)*Real.sqrt t

end WP.V5.Spectral.InverseCollarChain
