import Papers.WP.Proof.Geometry.ActualUniformInjectivity.OldProjection.Calibration
import Papers.WP.Proof.Geometry.ActualFilledWeightArea.Whole

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.ModifiedArea
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal Manifold
variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance projectionAreaDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance projectionAreaFree : IsCancelSMul C.lift.group ℍ := C.free
local instance projectionAreaMeasurable : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance projectionAreaBorel : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- Exact ORIGINAL quotient-area realization on ANY injective upstairs
Borel piece in the true upper half plane, not only a prechosen chart. -/
theorem old_projection_hyperbolic_piece (S : Set ℂ) (hS : MeasurableSet S)
    (hu : ∀z∈S, 0<z.im)
    (hinj : InjOn (fun z : ℂ => OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z)) S) :
    MeasurePreserving (fun z : ℂ => OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z))
      (((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (1/z.im^2))).restrict S)
      ((OrbitSurface.area C.lift.group).restrict
        ((fun z : ℂ => OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z)) '' S)) := by
  let f := fun z : ℂ => OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z)
  let U := UpperHalfPlane.coe ⁻¹' S
  have hf : Measurable f := (OrbitSurface.measurable_projection C.lift.group).comp original_ofComplex_measurable
  have hU : MeasurableSet U := UpperHalfPlane.measurable_coe hS
  have hI : InjOn (OrbitSurface.projection C.lift.group) U := by
    intro x hx y hy he
    apply UpperHalfPlane.coe_injective
    apply hinj hx hy
    simpa only [f,UpperHalfPlane.ofComplex_apply] using he
  refine ⟨hf,?_⟩
  apply Measure.ext
  intro T hT
  rw [Measure.map_apply hf hT,Measure.restrict_apply (hf hT),withDensity_apply _ ((hf hT).inter hS),
    Measure.restrict_apply hT]
  have hpiece : MeasurableSet (OrbitSurface.projection C.lift.group ⁻¹' T ∩ U) :=
    ((OrbitSurface.measurable_projection C.lift.group) hT).inter hU
  have hi : OrbitSurface.projection C.lift.group '' (OrbitSurface.projection C.lift.group ⁻¹' T ∩ U)=T∩f '' S := by
    ext q
    constructor
    · rintro ⟨x,⟨hx,hs⟩,rfl⟩
      exact ⟨hx,⟨(x:ℂ),hs,by simp only [f,UpperHalfPlane.ofComplex_apply]⟩⟩
    · rintro ⟨hq,z,hz,rfl⟩
      refine ⟨UpperHalfPlane.ofComplex z,⟨hq,?_⟩,rfl⟩
      change (UpperHalfPlane.ofComplex z:ℂ)∈S
      rw [show (UpperHalfPlane.ofComplex z:ℂ)=z from congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hu z hz))]
      exact hz
  have hcomplex : UpperHalfPlane.coe '' (OrbitSurface.projection C.lift.group ⁻¹' T ∩ U)=f ⁻¹' T∩S := by
    ext z
    constructor
    · rintro ⟨x,⟨hx,hs⟩,rfl⟩
      exact ⟨by simpa only [f,mem_preimage,UpperHalfPlane.ofComplex_apply] using hx,hs⟩
    · rintro ⟨hz,hs⟩
      refine ⟨UpperHalfPlane.ofComplex z,⟨hz,?_⟩,?_⟩
      · change (UpperHalfPlane.ofComplex z:ℂ)∈S
        rw [show (UpperHalfPlane.ofComplex z:ℂ)=z from congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hu z hs))]
        exact hs
      · exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hu z hs))
  have harea := OrbitSurface.area_image C.lift.group hpiece (hI.mono inter_subset_right)
  rw [hi,UpperHalfPlane.volume_eq_lintegral,hcomplex] at harea
  simp_rw [WP.Geometry.HyperbolicArea.density_eq_ofReal] at harea
  exact harea.symm

/-- The actual original smooth multiplier, same area and same projection
are transported on that piece. No volume compatibility field is input. -/
theorem old_projection_modified_piece (S : Set ℂ) (hS : MeasurableSet S)
    (hu : ∀z∈S, 0<z.im)
    (hinj : InjOn (fun z : ℂ => OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z)) S) :
    Measure.map (fun z : ℂ => OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z))
      (((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (oldWeight C z))).restrict S)=
      (modifiedOldMeasure C).restrict
        ((fun z : ℂ => OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z)) '' S) := by
  let f := fun z : ℂ => OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z)
  let w := fun q : OrbitSurface C.lift.group => ENNReal.ofReal (oldModifiedFactor C q)
  have hf : Measurable f := (OrbitSurface.measurable_projection C.lift.group).comp original_ofComplex_measurable
  have hw : Measurable w := (oldModifiedFactor_smooth C).continuous.measurable.ennreal_ofReal
  have hfcont : ContinuousOn f S := by
    intro z hz
    exact ((OrbitSurface.continuous_projection C.lift.group).continuousAt.comp
      (UpperHalfPlane.contMDiffAt_ofComplex (n:=(1:ℕ)) (hu z hz)).continuousAt).continuousWithinAt
  have him : MeasurableSet (f '' S) := hS.image_of_continuousOn_injOn hfcont hinj
  have hF : Measurable (w∘f) := hw.comp hf
  have hdensity : (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (oldWeight C z))=
      ((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (1/z.im^2))).withDensity (w∘f) := by
    rw [←withDensity_mul _ (by fun_prop) hF]
    apply withDensity_congr_ae
    filter_upwards with z
    change ENNReal.ofReal (oldWeight C z)=ENNReal.ofReal (1/z.im^2)*
      ENNReal.ofReal (oldModifiedFactor C (f z))
    rw [←ENNReal.ofReal_mul (by positivity : (0:ℝ)≤1/z.im^2)]
    apply congrArg ENNReal.ofReal
    change oldModifiedFactor C (f z)/z.im^2=(1/z.im^2)*oldModifiedFactor C (f z)
    ring
  rw [hdensity,restrict_withDensity hS,map_density_comp _ f hf w hw,
    (old_projection_hyperbolic_piece C S hS hu hinj).map_eq,←restrict_withDensity him,
    modified_old_measure_eq_smooth_density C]
end WP.V5.Spectral.UniformInjectivityPath
