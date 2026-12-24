import Papers.WP.Proof.Spectral.Funnel.NativeCoreRouting.CorePoint
import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.NativePantsChartTransport

/-! OWN original-native / literal double-core point and primitive routing.
All maps are induced by the SAME normal source coordinate and SAME actual
PSL conjugator. No point/primitive/isometry/filling identity is a new input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Spectral.NativeCoreRouting
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge WP.External.HyperbolicPacking WP.V5.Stage1
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.V5.Spectral.NativeSLPrimitiveProof WP.V5.Spectral.NativeCorePI1Proof
open WP.V5.Spectral.NativePantsBoundaryProof

variable {S : QuotientSurface.{u}} {Gamma Lambda : SurfaceGroup}
    (A : PrimitiveGeometry.{u,v} S) (CS : CoreCoordinateRealization S Gamma)
    (C : PSL2) (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (l : SL2Lift Lambda.val.group) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hi : Invariant l.group (CoreCover.coreDomain Lambda.val.group))
    (hc : IsClosed (CoreCover.coreDomain Lambda.val.group))
    (hconv : GeodesicallyConvex (CoreCover.coreDomain Lambda.val.group))
    (hgeo : LocallyGeodesicBoundary (CoreCover.coreDomain Lambda.val.group))
    (o : ℍ) (ho : o∈interior (CoreCover.coreDomain Lambda.val.group))
    (hB : IsCompact (boundary l.group (CoreCover.coreDomain Lambda.val.group)))
    (hf : OrbitSurface.area l.group (imageDomain l.group (CoreCover.coreDomain Lambda.val.group))≠⊤)

def nativeToOriginalCore : S.Point ≃ₜ ((CoreDoubleSeam.borderedGeometry l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf)).surface.Point :=
  (nativeCoreSLHomeomorph CS C hC l).trans ((originalCorePointHomeomorph l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf)).symm

def nativeToOriginalPrimitive : A.Primitive ≃ ((CoreDoubleSeam.borderedGeometry l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf)).curves.Primitive :=
  (nativePrimitiveSLEquiv A CS C hC l).trans ((corePrimitiveSLEquiv l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf)).symm

lemma nativeToOriginalCore_value (p : S.Point) :
    ((originalCorePointHomeomorph l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf) (nativeToOriginalCore CS C hC l hi hc hconv hgeo o ho hB hf p)).val=
      nativeCoreSLPoint CS C hC l p := by
  change ((originalCorePointHomeomorph l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf) (((originalCorePointHomeomorph l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf)).symm (nativeCoreSLHomeomorph CS C hC l p))).val=_
  rw [((originalCorePointHomeomorph l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf)).apply_symm_apply]
  rfl

lemma nativeToOriginalPrimitive_class (a : A.Primitive) :
    (corePrimitiveSLEquiv l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf) (nativeToOriginalPrimitive A CS C hC l hi hc hconv hgeo o ho hB hf a)=
      nativePrimitiveSLEquiv A CS C hC l a := by
  exact ((corePrimitiveSLEquiv l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf)).apply_symm_apply _

lemma nativeToOriginalPrimitive_length (a : A.Primitive) :
    ((CoreDoubleSeam.borderedGeometry l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf)).curves.length (nativeToOriginalPrimitive A CS C hC l hi hc hconv hgeo o ho hB hf a)=
      A.length a := by
  rw [←corePrimitiveSLEquiv_length l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf,
    nativeToOriginalPrimitive_class,nativePrimitiveSLEquiv_length]

lemma nativeToOriginalPrimitive_trace (a : A.Primitive) :
    ((CoreDoubleSeam.borderedGeometry l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf)).curves.trace (nativeToOriginalPrimitive A CS C hC l hi hc hconv hgeo o ho hB hf a)=
      nativeToOriginalCore CS C hC l hi hc hconv hgeo o ho hB hf '' A.trace a := by
  let f : ((CoreDoubleSeam.borderedGeometry l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf)).surface.Point→OrbitSurface l.group := fun p=>((originalCorePointHomeomorph l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf) p).val
  have hinj : Function.Injective f := Subtype.val_injective.comp ((originalCorePointHomeomorph l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf)).injective
  apply hinj.image_injective
  calc
    f '' ((CoreDoubleSeam.borderedGeometry l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf)).curves.trace (nativeToOriginalPrimitive A CS C hC l hi hc hconv hgeo o ho hB hf a)
        = Classes.trace l.group (nativePrimitiveSLEquiv A CS C hC l a) := by
          rw [show f '' _=Subtype.val '' ((originalCorePointHomeomorph l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf) '' _) by rw [image_image],
            originalCorePoint_trace,nativeToOriginalPrimitive_class]
    _ = nativeCoreSLPoint CS C hC l '' A.trace a :=
      nativePrimitiveSLEquiv_trace CS C hC l A a
    _ = f '' (nativeToOriginalCore CS C hC l hi hc hconv hgeo o ho hB hf '' A.trace a) := by
      rw [image_image]
      apply Set.image_congr
      intro p _hp
      exact (nativeToOriginalCore_value CS C hC l hi hc hconv hgeo o ho hB hf p).symm

/-- Actual closed intrinsic boundary membership, not only its cardinality. -/
lemma nativeToOriginalCore_boundary (p : S.Point) :
    p∈S.project '' frontier S.domain ↔
      nativeToOriginalCore CS C hC l hi hc hconv hgeo o ho hB hf p∈
        ((CoreDoubleSeam.borderedGeometry l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf)).surface.project '' frontier ((CoreDoubleSeam.borderedGeometry l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf)).surface.domain := by
  have hfirst := native_core_boundary_iff CS C hC l p
  let q := nativeToOriginalCore CS C hC l hi hc hconv hgeo o ho hB hf p
  have hsecond := originalCorePoint_boundary l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf q
  have heq : (originalCorePointHomeomorph l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf) q=nativeCoreSLHomeomorph CS C hC l p := by
    change (originalCorePointHomeomorph l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf) (((originalCorePointHomeomorph l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf)).symm (nativeCoreSLHomeomorph CS C hC l p))=_
    exact ((originalCorePointHomeomorph l.group (CoreCover.coreDomain Lambda.val.group) hi hc hconv hgeo o ho hB hf)).apply_symm_apply _
  rw [heq] at hsecond
  exact hfirst.trans hsecond.symm

end WP.V5.Spectral.NativeCoreRouting
