import Papers.WP.Proof.Spectral.ActualFilledLowSpace.Space

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledLowSpace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.RawLowSpace WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledLinearH1
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.ModifiedArea WP.V5.Spectral.WeakRealForm
open WP.V5.Spectral.ShortCollarSelection WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance massDetectionDiscrete : DiscreteTopology C.lift.group:=C.discrete
local instance massDetectionFree : IsCancelSMul C.lift.group ℍ:=C.free
local instance massDetectionFiniteArea : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group):=⟨(source_actual_area_finite C).lt_top⟩
local instance massDetectionMeasurable : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance massDetectionBorel : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩
variable (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))

open WP.V5.Spectral.CuspRelative WP.V5.Spectral.FilledWeightArea
open WP.V5.Spectral.ActualSmoothL2 WP.V5.Stage1.CriticalTrials

/-- FULL original area is absolutely continuous with respect to the
actual complete cap-plus-collar modified area. This uses the genuine
positive smooth density, not the earlier cusp-only measure. -/
theorem original_area_absolutelyContinuous_modified :
    OrbitSurface.area C.lift.group≪modifiedOldMeasure C := by
  rw [modified_old_measure_eq_smooth_density C]
  apply withDensity_absolutelyContinuous'
  · exact (oldModifiedFactor_smooth C).continuous.measurable.ennreal_ofReal.aemeasurable
  · exact Filter.Eventually.of_forall (fun q=>(ENNReal.ofReal_pos.mpr (oldModifiedFactor_positive C q)).ne')

/-- No AE kernel on the SAME actual modified mass. Original smoothness,
pointwise filling and density positivity discharge the obligation. -/
theorem filledLowSpace_ae_detect (root:FilledPoint C.lift.group) (t:ℝ) (f:filledLowSpace C hG t)
    (hf:f.val=ᵐ[(sourcePointed C root).measure]0) : f=0 := by
  change f.val=ᵐ[WP.V5.Geometry.ConformalNormal.areaMeasure (WP.V5.Spectral.FilledWeightCocycle.actualWeight C)]0 at hf
  rw [actual_weight_area_eq_modified_measure C,filledModifiedMeasure] at hf
  have hmod:∀ᵐq∂modifiedOldMeasure C,f.val (oldPoint C.lift.group q)=0:=
    (oldPoint_isOpenEmbedding C.lift.group).measurableEmbedding.ae_map_iff.mp hf
  have hold:(fun q=>f.val (oldPoint C.lift.group q))=ᵐ[OrbitSurface.area C.lift.group]0:=
    (original_area_absolutelyContinuous_modified C).ae_eq hmod
  have hsm:=rawWindow_smooth C.lift.group hG t ⟨_,filledLowSpace_old_mem C hG t f⟩
  have heq:(fun q=>f.val (oldPoint C.lift.group q))=0:=
    original_smooth_eq_of_ae C.lift.group _ _ hsm (smoothSquareIntegrable_zero C.lift.group) hold
  apply Subtype.ext
  funext p
  cases p with
  | inl q=>exact congrFun heq q
  | inr d=>exact filledLowSpace_center_zero C hG t f d

/-- The precise real-form mass nondegeneracy required by the net theorem,
without a paper-specific assumed norm injection or orthogonality field. -/
theorem realPart_mass_detect (root:FilledPoint C.lift.group) (t:ℝ)
    (v:realPartSpace (filledLowSpace C hG t))
    (hv:v.val=ᵐ[(sourcePointed C root).measure]0) : v=0 := by
  have hc:(fun p=>(v.val p:ℂ))∈filledLowSpace C hG t:=
    real_cast_mem _ (filledLowSpace_conjugate C hG t) v
  have hcae:(fun p=>(v.val p:ℂ))=ᵐ[(sourcePointed C root).measure]0:=by
    filter_upwards [hv] with p hp
    change (v.val p:ℂ)=0
    exact congrArg Complex.ofReal (show v.val p=0 from hp)
  have he:=filledLowSpace_ae_detect C hG root t ⟨_,hc⟩ hcae
  apply Subtype.ext
  funext p
  have hz:=congrFun (congrArg Subtype.val he) p
  change (v.val p:ℂ)=(0:ℂ) at hz
  exact congrArg Complex.re hz
end WP.V5.Spectral.FilledLowSpace
