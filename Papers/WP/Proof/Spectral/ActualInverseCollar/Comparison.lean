import Papers.WP.Proof.Spectral.ActualInverseCollar.Specification

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.InverseCollarChain
open WP WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.ShortCollarSelection
open WP.V5.Spectral.FilledLowSpace WP.V5.Spectral.RawLowSpace WP.V5.Spectral.WeakRealForm
open WP.V5.Spectral.NetLowCount WP.V5.Spectral.NormalWeakH1 WP.V5.Spectral.CompactPositiveMinmax
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.ModifiedArea
open WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩
local instance : CompactSpace (FilledPoint C.lift.group):=normal_source_filling_compact C
local instance : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group):=⟨(source_actual_area_finite C).lt_top⟩

/-- The actual existing norm bound fixes the paper constants literally:
c0=9 and c1=8. This is the SAME function, modified mass and original
closed form, before taking any low-space restriction. -/
theorem original_norm_constants
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (f:ActualPDE.Surface C.lift.group→ℂ)(hf:ActualPDE.IsSmoothSquareIntegrable C.lift.group f):
 (∫⁻q,ENNReal.ofReal (‖f q‖^2) ∂OrbitSurface.area C.lift.group)≤
  ENNReal.ofReal normMassConstant*(∫⁻p,ENNReal.ofReal (‖WP.V5.Spectral.FilledCuspMeasure.extendFunction C f p‖^2)
    ∂filledModifiedMeasure C)+
  ENNReal.ofReal normEnergyConstant*WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.2.toLp f):=by
 simpa only [normMassConstant,normEnergyConstant,ENNReal.ofReal_ofNat] using actual_modified_norm_control C hG f hf

/-- Conditional OWN application of ONLY the developing NORMAL compact
variational target. It is not yet an unconditional paper theorem. The
integer original count is identified before the ENat comparison, with
no toNat of an infinite modified count. -/
theorem original_count_le_modified_of_normal_minmax
 (hMinmax:CompactWeakH1PositiveMinmaxTarget)
 (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
 (root:FilledPoint C.lift.group)(t:ℝ)(ht:0≤t)(hsmall:t≤1/16):
 ∃k:ℕ,ActualOperator.lowEnergyMeasure C.lift.group hG {e|e.val≤t}=(k:ℝ≥0∞) ∧
   (k:ℕ∞)≤positiveEigenCount (sourcePointed C root) (sourceGeometry C root).toConformalRealization
     (2*normMassConstant*t):=by
 let X:=sourcePointed C root
 let G:=sourceGeometry C root
 let : CompactSpace X:=inferInstanceAs (CompactSpace (FilledPoint C.lift.group))
 let : ConnectedSpace X:=inferInstanceAs (ConnectedSpace (FilledPoint C.lift.group))
 let S:=filledLowSpace C hG t
 let T:=realPartSpace S
 let : FiniteDimensional ℝ T:=(reLinear S).finiteDimensional_range
 have hBound:=hMinmax X G T (lowDerivative C hG t (1,0)) (lowDerivative C hG t (0,1))
   (actual_low_real_form_h1 C hG root t ht) (realPart_mass_detect C hG root t)
   (18*t) (mul_nonneg (by norm_num) ht) (actual_low_real_form_rayleigh C hG root t ht hsmall)
 have hDim:Module.finrank ℝ T=Module.finrank ℂ S:=real_form_finrank S (filledLowSpace_conjugate C hG t)
 refine ⟨Module.finrank ℂ S-1,(filledLowSpace_dimension_minus_one_eq_original_count C hG t).symm,?_⟩
 rw [hDim] at hBound
 simpa only [twice_norm_mass] using hBound

end WP.V5.Spectral.InverseCollarChain
