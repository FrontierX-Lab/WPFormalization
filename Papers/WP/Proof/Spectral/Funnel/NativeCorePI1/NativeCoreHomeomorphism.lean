import Papers.WP.Proof.Spectral.Funnel.NativeCorePI1.LiftCoreTopology
import Papers.WP.Proof.Local.Targets.MeasuredQuotients

/-! A genuine homeomorphism onto the actual SL core subspace, with the
literal previously defined nativeCoreSLPoint as its ambient point map. -/
noncomputable section
set_option autoImplicit false
universe u
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Spectral.NativeCorePI1Proof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Spectral.NativeSLPrimitiveProof

variable {S : QuotientSurface.{u}} {Gamma Lambda : SurfaceGroup}
    (CS : CoreCoordinateRealization S Gamma) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (l : SL2Lift Lambda.val.group)

def nativeOriginalCoreHomeomorph : CorePoint Gamma ≃ₜ S.Point where
  toEquiv := CS.point
  continuous_toFun := by
    let := metricSpaceFromSpecification Gamma CS.geometry
    have h := CS.pointIsometry.continuous
    change @Continuous (CorePoint Gamma) S.Point
      (TopologicalSpace.induced Subtype.val
        (metricSpaceFromSpecification Gamma CS.geometry).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
      _ CS.point at h
    rw [WP.V5.Local.Statements.quotient_native_topology] at h
    exact h
  continuous_invFun := by
    let := metricSpaceFromSpecification Gamma CS.geometry
    have h := CS.pointIsometry.symm.continuous
    change @Continuous S.Point (CorePoint Gamma) _
      (TopologicalSpace.induced Subtype.val
        (metricSpaceFromSpecification Gamma CS.geometry).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
      CS.point.symm at h
    rw [WP.V5.Local.Statements.quotient_native_topology] at h
    exact h

def nativeCoreSLHomeomorph :
    S.Point ≃ₜ Space l.group (CoreCover.coreDomain Lambda.val.group) :=
  (nativeOriginalCoreHomeomorph CS).symm.trans
    ((conjugateCoreHomeomorph Gamma Lambda C hC).trans (liftCoreHomeomorph Lambda l).symm)

@[simp] lemma nativeCoreSLHomeomorph_val (p : S.Point) :
    (nativeCoreSLHomeomorph CS C hC l p).val=nativeCoreSLPoint CS C hC l p := rfl

lemma nativeCoreSLPoint_continuous : Continuous (nativeCoreSLPoint CS C hC l) :=
  continuous_subtype_val.comp (nativeCoreSLHomeomorph CS C hC l).continuous

def nativeCoreSLMap : C(S.Point,WP.Geometry.HyperbolicModel.OrbitSurface l.group) :=
  ⟨nativeCoreSLPoint CS C hC l,nativeCoreSLPoint_continuous CS C hC l⟩

lemma nativeCoreSLMap_factorization : nativeCoreSLMap CS C hC l=
    (WP.V5.Stage1.CorePI1.orbitInclusion l.group (CoreCover.coreDomain Lambda.val.group)).comp
      (toContinuousMap (nativeCoreSLHomeomorph CS C hC l)) := rfl

end WP.V5.Spectral.NativeCorePI1Proof
