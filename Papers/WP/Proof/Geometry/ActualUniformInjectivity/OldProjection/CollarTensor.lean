import Papers.WP.Proof.Geometry.ActualUniformInjectivity.OldProjection.Speed
import Papers.WP.Proof.Geometry.ActualModifiedLocalModels.PhysicalWeight

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.CuspRelative
open WP.V5.Spectral.CollarGeometry WP.V5.Spectral.CollarInflation
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.ModifiedLocalModels WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.RelativeCollar WP.V5.Stage1.FermiCollar Set
open Axial Axial.Classification FreeLoops
open scoped UpperHalfPlane MatrixGroups
variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- SAME full cap-plus-collar factor on the entire actual six-b collar,
including BOTH interfaces and EVERY angular value. -/
lemma full_buffer_factor (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c≤collarDelta) (r theta : ℝ)
    (hr : oldFermiDensity (translationLength (classDeck C.lift.group c)) r≤6*collarB) :
    oldModifiedFactor C (actualFermiMap C.lift.group
      (conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c))
      (translationLength (classDeck C.lift.group c)) (r,theta))=
    (inflatedDensity collarB (oldFermiDensity (translationLength (classDeck C.lift.group c)) r)/
      oldFermiDensity (translationLength (classDeck C.lift.group c)) r)^2 := by
  have hm : c∈sourceShortClasses C := (mem_allShortClasses C.lift.group (source_actual_area_finite C) c).mpr hc
  have hq : actualFermiMap C.lift.group
      (conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c))
      (translationLength (classDeck C.lift.group c)) (r,theta)∈classBufferedRegion C.lift.group c :=
    ⟨(r,theta),hr,rfl⟩
  rw [oldModifiedFactor,capFactor_eq_one_on_collar C c hm _ hq,one_mul,
    GlobalCollarFactor.globalFactor_eq_single C c hm _ hq,
    RelativeCollar.relativeFactor_actual_point C c hc r theta hr]

lemma isothermal_frame_physical (P : SL(2,ℝ)) (ell : ℝ) (hell : ell≠0) (z : ℂ)
    (hz : -(Real.pi/2)<ell*z.re ∧ ell*z.re<Real.pi/2) :
    UpperHalfPlane.ofComplex (frameIsothermal P ell z)=
      P • fermiPoint (isothermalRadius ell z.re) (ell*z.im) := by
  have hr := actual_fermi_point_isothermal ell (isothermalRadius ell z.re) z.im hell
  rw [isothermal_height_radius ell z.re hell hz,Complex.re_add_im] at hr
  change UpperHalfPlane.ofComplex ((P • UpperHalfPlane.ofComplex (rawIsothermalPoint ell z):ℍ):ℂ)=_
  rw [UpperHalfPlane.ofComplex_apply,←hr,UpperHalfPlane.ofComplex_apply]

/-- The ORIGINAL actual tensor, pulled back through the actual positive
axis frame, is F²|dz|² on the whole buffer. This is not an abstract frame
coefficient in place of the original source weight. -/
theorem actual_buffer_tensor (c : Classes.Primitive C.lift.group)
    (hc : Classes.length C.lift.group c≤collarDelta) (z : ℂ)
    (hz : -(Real.pi/2)<translationLength (classDeck C.lift.group c)*z.re ∧
      translationLength (classDeck C.lift.group c)*z.re<Real.pi/2)
    (hf : isothermalOldDensity (translationLength (classDeck C.lift.group c)) z.re≤6*collarB) :
    let P := conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c)
    let ell := translationLength (classDeck C.lift.group c)
    oldWeight C (frameIsothermal P ell z)*‖deriv (frameIsothermal P ell) z‖^2=
      (isothermalInflatedDensity collarB ell z.re)^2 := by
  let P := conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c)
  let ell := translationLength (classDeck C.lift.group c)
  have hell : 0<ell := translationLength_pos _ (classDeck_hyperbolic C.lift.group c)
  have hpoint := isothermal_frame_physical P ell hell.ne' z hz
  have hmap : OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex (frameIsothermal P ell z))=
      actualFermiMap C.lift.group P ell (isothermalRadius ell z.re,z.im) := by
    rw [hpoint]
    rfl
  have hfac := full_buffer_factor C c hc (isothermalRadius ell z.re) z.im
    (by rwa [isothermal_old_density_radius ell z.re hell.ne' hz])
  have hraw : UpperHalfPlane.ofComplex (rawIsothermalPoint ell z)=
      fermiPoint (isothermalRadius ell z.re) (ell*z.im) := by
    have hr := actual_fermi_point_isothermal ell (isothermalRadius ell z.re) z.im hell.ne'
    rw [isothermal_height_radius ell z.re hell.ne' hz,Complex.re_add_im] at hr
    rw [←hr,UpperHalfPlane.ofComplex_apply]
  have hframe : frameFactor P ell (UpperHalfPlane.ofComplex (frameIsothermal P ell z))=
      (inflatedDensity collarB (oldFermiDensity ell (isothermalRadius ell z.re))/
        oldFermiDensity ell (isothermalRadius ell z.re))^2 := by
    rw [hpoint,←hraw]
    rw [RelativeCollar.frameFactor,frameRadial_isothermal P ell z hz]
  have he : oldWeight C (frameIsothermal P ell z)=frameWeight P ell (frameIsothermal P ell z) := by
    unfold oldWeight frameWeight
    rw [hmap,hfac,←hframe]
  change oldWeight C (frameIsothermal P ell z)*‖deriv (frameIsothermal P ell) z‖^2=_
  rw [he]
  exact actual_frame_weight_isothermal P ell hell z hz
end WP.V5.Spectral.UniformInjectivityPath
