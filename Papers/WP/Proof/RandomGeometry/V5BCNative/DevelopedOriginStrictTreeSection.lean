import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginSection
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedAbscissaTime
import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.ClassicalRealization
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AtlasPrimitive
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility

/-! Read the canonical origin lift on the same physical PSL quotient of a
strict finite tree, through its existing coherent SL cusp atlas. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Stage1.CuspFourier

private def originCuspSectionEquiv {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (j : Fin n) :
    originSectionRegion C.lift.group (C.atlas.scaling (C.labels j)) ≃ᵐ
      WP.Geometry.HyperbolicModel.OrbitSurface C.lift.group :=
  let _ := C.discrete
  let _ := C.free
  originSectionEquiv C.lift.group (C.atlas.scaling (C.labels j))
    (C.atlas.generator (C.labels j))
    (atlas_generator_primitive C.lift.group C.atlas (C.labels j))
    (atlas_generator_signed_frame C.lift.group C.atlas (C.labels j))

/-- The nearest lift of the actual labelled cusp in the original quotient.
The source chart, signed generator and group are all the existing ones. -/
def originCuspSection {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (j : Fin n) (q : OrbitSurface Γ) : ℍ :=
  ((originCuspSectionEquiv C j).symm ((liftEquiv Γ C.lift).symm q)).val

theorem measurable_originCuspSection {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (j : Fin n) : Measurable (originCuspSection C j) :=
  measurable_subtype_coe.comp ((originCuspSectionEquiv C j).symm.measurable.comp
    (liftEquiv_symm_continuous Γ C.lift).measurable)

theorem projection_originCuspSection {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (j : Fin n) (q : OrbitSurface Γ) :
    projection Γ (originCuspSection C j q) = q := by
  let e := originCuspSectionEquiv C j
  let a := (liftEquiv Γ C.lift).symm q
  change liftForward Γ C.lift (e (e.symm a)) = q
  rw [e.apply_symm_apply]
  exact (liftEquiv Γ C.lift).apply_symm_apply q

theorem originCuspSection_mem {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (j : Fin n) (q : OrbitSurface Γ) :
    originCuspSection C j q ∈ originSectionRegion C.lift.group (C.atlas.scaling (C.labels j)) :=
  ((originCuspSectionEquiv C j).symm ((liftEquiv Γ C.lift).symm q)).property

theorem originCuspSection_eq_of_mem {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (j : Fin n) {z : ℍ}
    (hz : z ∈ originSectionRegion C.lift.group (C.atlas.scaling (C.labels j))) :
    originCuspSection C j (projection Γ z) = z := by
  apply originSectionRegion_injOn C.lift.group (C.atlas.scaling (C.labels j))
    (originCuspSection_mem C j (projection Γ z)) hz
  apply (liftForward_bijective Γ C.lift).injective
  change projection Γ (originCuspSection C j (projection Γ z)) = projection Γ z
  exact projection_originCuspSection C j (projection Γ z)

private def actualOriginIndex (t : FiniteTree) : Fin (t.1.numLeaves + 2) :=
  ⟨t.1.numLeaves + 1,by omega⟩

/-- Actual horizontal readout of the original finite cut in the unit-period
origin frame. Its input is the original PSL quotient point, not an unrelated
triangle sample or a choice of lift in an auxiliary surface. -/
def finiteOriginSectionAbscissa (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (q : OrbitSurface (actualGroup R.geometry.atlas R.geometry.holonomy)) : ℝ :=
  let j := actualOriginIndex t.val
  (((R.cusps.atlas.scaling (R.cusps.labels j))⁻¹) • originCuspSection R.cusps j q).re

theorem measurable_finiteOriginSectionAbscissa (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) : Measurable (finiteOriginSectionAbscissa t R) :=
  let j := actualOriginIndex t.val
  ((UpperHalfPlane.continuous_re.comp
    (isometry_smul ℍ (R.cusps.atlas.scaling (R.cusps.labels j))⁻¹).continuous).measurable).comp
    (measurable_originCuspSection R.cusps j)

theorem finiteOriginSectionAbscissa_mem (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (q : OrbitSurface (actualGroup R.geometry.atlas R.geometry.holonomy)) :
    finiteOriginSectionAbscissa t R q ∈ Ico (0 : ℝ) 1 :=
  (originCuspSection_mem R.cusps (actualOriginIndex t.val) q).1

/-- The quotient readout obtained by composing the genuine cusp lift with
the inverse abscissa of a specified continuous increasing contour. -/
theorem measurable_finiteOriginContourReadout (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (abscissa : I → ℝ) (hA : Monotone abscissa) :
    Measurable (fun q => developedContourTime abscissa (finiteOriginSectionAbscissa t R q)) := by
  let S := OrbitSurface (actualGroup R.geometry.atlas R.geometry.holonomy)
  exact (measurable_developedContourTime (fun _ : S => abscissa) (fun _ => hA)
    (fun _ => measurable_const)).comp
      (measurable_id.prodMk (measurable_finiteOriginSectionAbscissa t R))

end WP.V5.Brownian.BC
