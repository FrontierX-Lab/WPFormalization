import Papers.WP.Proof.Geometry.ActualUniformInjectivity.ProjectionArea.Area

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.ModifiedArea
open WP.V5.Geometry.ConformalNormal
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal Manifold
variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance projectionFilledDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance projectionFilledFree : IsCancelSMul C.lift.group ℍ := C.free
local instance projectionFilledMeasurable : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance projectionFilledBorel : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

lemma oldProjection_measurable : Measurable (oldProjection C) :=
  (continuous_oldPoint C.lift.group).measurable.comp
    ((OrbitSurface.measurable_projection C.lift.group).comp original_ofComplex_measurable)

/-- SAME actual filled measure on ANY true injective upper-plane piece.
This uses the original old-point map, not an alternate filled carrier. -/
theorem old_projection_filled_piece (S : Set ℂ) (hS : MeasurableSet S)
    (hu : ∀z∈S, 0<z.im)
    (hinj : InjOn (fun z : ℂ => OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z)) S) :
    Measure.map (oldProjection C)
      (((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (oldWeight C z))).restrict S)=
      (areaMeasure (actualWeight C)).restrict (oldProjection C '' S) := by
  let f := fun z : ℂ => OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z)
  let Q := f '' S
  have hf : Measurable f := (OrbitSurface.measurable_projection C.lift.group).comp original_ofComplex_measurable
  have hfcont : ContinuousOn f S := by
    intro z hz
    exact ((OrbitSurface.continuous_projection C.lift.group).continuousAt.comp
      (UpperHalfPlane.contMDiffAt_ofComplex (n:=(1:ℕ)) (hu z hz)).continuousAt).continuousWithinAt
  have hQ : MeasurableSet Q := hS.image_of_continuousOn_injOn hfcont hinj
  have hmold := (continuous_oldPoint C.lift.group).measurable
  have hQold : MeasurableSet (oldPoint C.lift.group '' Q) :=
    (oldPoint_isOpenEmbedding C.lift.group).measurableEmbedding.measurableSet_image.mpr hQ
  have hin : Function.Injective (oldPoint C.lift.group) := fun _ _ h => Sum.inl_injective h
  have himage : oldProjection C '' S=oldPoint C.lift.group '' Q := by
    change oldProjection C '' S=oldPoint C.lift.group '' (f '' S)
    rw [image_image]
    rfl
  calc
    _ = Measure.map (oldPoint C.lift.group) (Measure.map f
        (((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (oldWeight C z))).restrict S)) := by
      rw [Measure.map_map hmold hf]
      rfl
    _ = Measure.map (oldPoint C.lift.group) ((modifiedOldMeasure C).restrict Q) := by
      rw [old_projection_modified_piece C S hS hu hinj]
    _ = (filledModifiedMeasure C).restrict (oldPoint C.lift.group '' Q) := by
      rw [filledModifiedMeasure,Measure.restrict_map hmold hQold,hin.preimage_image]
    _ = _ := by rw [actual_weight_area_eq_modified_measure C,himage]

/-- Exact actual new area of the projected original coordinate piece.
The normal tensor, measure and all normalization factors remain literal. -/
theorem old_projection_image_area (S : Set ℂ) (hS : MeasurableSet S)
    (hu : ∀z∈S, 0<z.im)
    (hinj : InjOn (fun z : ℂ => OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z)) S) :
    areaMeasure (actualWeight C) (oldProjection C '' S)=
      ∫⁻z in S, ENNReal.ofReal (oldWeight C z) := by
  have hh := congrArg (fun mu : Measure (FilledPoint C.lift.group) => mu univ)
    (old_projection_filled_piece C S hS hu hinj)
  rw [Measure.map_apply (oldProjection_measurable C) MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,Measure.restrict_apply_univ,withDensity_apply _ hS] at hh
  exact hh.symm
end WP.V5.Spectral.UniformInjectivityPath
