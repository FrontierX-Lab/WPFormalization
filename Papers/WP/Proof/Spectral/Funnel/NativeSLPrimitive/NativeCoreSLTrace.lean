import Papers.WP.Proof.Spectral.Funnel.NativeSLPrimitive.NativeCoreSLClasses
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility

/-! The primitive bijection preserves the actual full projected geodesic
trace on the original native model and literal SL quotient, not just length. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral.NativeSLPrimitiveProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Spectral.QuotientConjugacyProof
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge Set
open scoped UpperHalfPlane MatrixGroups

variable {S : QuotientSurface.{u}} {Gamma Lambda : SurfaceGroup}
    (CS : CoreCoordinateRealization S Gamma) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (l : SL2Lift Lambda.val.group)

def nativeCoreSLPoint (p : S.Point) : WP.Geometry.HyperbolicModel.OrbitSurface l.group :=
  (WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph Lambda l).symm
    (conjugatePoint Gamma Lambda C hC (CS.point.symm p).val)

lemma nativeCoreSLPoint_project (z : ℍ) (hz : z∈S.domain) :
    nativeCoreSLPoint CS C hC l (S.project z)=
      WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (nativeSLPlane CS C z) := by
  rw [CS.domain_eq] at hz
  obtain ⟨w,hw,rfl⟩:=hz
  rw [←CS.point_projection w hw]
  unfold nativeCoreSLPoint
  rw [CS.point.symm_apply_apply]
  change (WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph Lambda l).symm
    (projection Lambda (C • w))=WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
      (nativeSLPlane CS C (CS.coordinate • w))
  have he : nativeSLPlane CS C (CS.coordinate • w)=C • w := by
    change (C*CS.coordinate⁻¹) • (CS.coordinate • w)=C • w
    simp only [smul_smul,mul_assoc,inv_mul_cancel,mul_one]
  rw [he]
  apply (WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph Lambda l).injective
  exact (WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph Lambda l).apply_symm_apply _

lemma nativePrimitiveSLEquiv_trace [IsCancelSMul l.group ℍ]
    (A : PrimitiveGeometry.{u,v} S) (a : A.Primitive) :
    Classes.trace l.group (nativePrimitiveSLEquiv A CS C hC l a)=
      nativeCoreSLPoint CS C hC l '' A.trace a := by
  change WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ''
    range (Classes.representative l.group (Classes.classOf l.group _)).axis=_
  rw [Classes.trace_class]
  change WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ''
    range (nativeSLPlane CS C ∘ (A.representative a).axis)=
      nativeCoreSLPoint CS C hC l '' (S.project '' range (A.representative a).axis)
  rw [range_comp,image_image,image_image]
  apply Set.image_congr
  intro z hz
  obtain ⟨t,rfl⟩:=hz
  exact (nativeCoreSLPoint_project CS C hC l _ ((A.representative a).in_domain t)).symm

end WP.V5.Spectral.NativeSLPrimitiveProof
