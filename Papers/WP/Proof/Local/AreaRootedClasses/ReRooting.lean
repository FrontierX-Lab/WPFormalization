import Papers.WP.Proof.Local.AreaRootedClasses.Law
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateArea

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types true
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.AreaRootedClasses
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Statements
open WP.V5.Local.SurfaceRooting WP.V5.MeasuredGeometry
open WP.V5.Spectral.QuotientConjugacyProof

/-- Original Γ read at h is exactly h^-1 Γ h, not a selected surface. -/
theorem reframed_group_map (Gamma : SurfaceGroup) (h : PSL2) :
    Gamma.val.group.map (MulAut.conj h⁻¹).toMonoidHom=(reframedSurface Gamma h).val.group := by
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    change h*(h⁻¹*b*(h⁻¹)⁻¹)*h⁻¹ ∈ Gamma.val.group
    have he : h*(h⁻¹*b*(h⁻¹)⁻¹)*h⁻¹=b := by group
    rw [he]
    exact hb
  · intro ha
    refine ⟨h*a*h⁻¹,ha,?_⟩
    change h⁻¹*(h*a*h⁻¹)*(h⁻¹)⁻¹=a
    group

/-- TRUE whole-surface metric, FULL-area and root identification: an actual
area-rooted original quotient at h·I is the read quotient rooted at I. -/
theorem rootedMeasuredIsometry_reframed (C : QuotientClassicalGeometry)
    (Gamma : SurfaceGroup) (h : PSL2) :
    RootedMeasuredIsometry
      (quotientPointedAt C Gamma (projection Gamma (h • UpperHalfPlane.I))).toPointedMeasured
      (quotientPointed C (reframedSurface Gamma h)).toPointedMeasured := by
  let Delta := reframedSurface Gamma h
  let e := conjugatePointIsometry Gamma Delta h⁻¹ (reframed_group_map Gamma h)
    (C.geometry Gamma) (C.geometry Delta)
  refine ⟨e,?_,?_⟩
  · change conjugatePoint Gamma Delta h⁻¹ (reframed_group_map Gamma h)
      (projection Gamma (h • UpperHalfPlane.I))=projection Delta UpperHalfPlane.I
    rw [conjugatePoint_projection,inv_smul_smul]
  · change (area Gamma).map (conjugatePoint Gamma Delta h⁻¹ (reframed_group_map Gamma h))=area Delta
    exact (conjugatePoint_measurePreserving Gamma Delta h⁻¹ (reframed_group_map Gamma h)
      (C.geometry Gamma) (C.geometry Delta)).map_eq

/-- Exact equality of the actual ProperGHP classes. No orientation/IRS
uniqueness is inferred after the forgetful class map. -/
theorem quotientClass_reframed_eq_rootAt (C : QuotientClassicalGeometry)
    (Gamma : SurfaceGroup) (h : PSL2) :
    quotientClass C (reframedSurface Gamma h)=
      toProperGHP (quotientPointedAt C Gamma (projection Gamma (h • UpperHalfPlane.I))) :=
  (Quot.sound (r := fun X Y : ProperPointedMeasured =>
    RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured)
    (rootedMeasuredIsometry_reframed C Gamma h)).symm

/-- The normalized angle disappears ONLY after forgetting the frame and
orientation; the original area-root is still exactly the same point. -/
theorem quotientClass_modelFrame_eq_rootAt (C : QuotientClassicalGeometry)
    (Gamma : SurfaceGroup) (p : ℍ × ℝ) :
    quotientClass C (reframedSurface Gamma (modelFrame p))=
      toProperGHP (quotientPointedAt C Gamma (projection Gamma p.1)) := by
  rw [quotientClass_reframed_eq_rootAt,modelFrame_smul_I]

end WP.V5.Local.AreaRootedClasses
