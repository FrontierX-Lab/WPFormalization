import Papers.WP.Proof.Spectral.Funnel.NativeCorePI1.NativeCorePI1
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Catalogue

/-! FULL actual projected-frontier transport, not merely containment of a
selected cuff axis in the convex-core frontier. -/
noncomputable section
set_option autoImplicit false
universe u
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Spectral.NativeCoreFrontierProof
open Set WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Spectral.NativeSLPrimitiveProof WP.V5.Spectral.NativeCorePI1Proof

variable {S : QuotientSurface.{u}} {Gamma Lambda : SurfaceGroup}
    (CS : CoreCoordinateRealization S Gamma) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (l : SL2Lift Lambda.val.group)

include CS in
lemma native_domain_closed : IsClosed S.domain := by
  rw [CS.domain_eq]
  exact (Homeomorph.smul CS.coordinate).isClosed_image.mpr
    (CoreCover.coreDomain_closed Gamma.val.group)

include hC in
lemma nativeSL_frontier : nativeSLPlane CS C '' frontier S.domain=
    frontier (CoreCover.coreDomain Lambda.val.group) := by
  rw [←nativeSL_domain CS C hC]
  exact (nativeSLPlane CS C).toHomeomorph.image_frontier S.domain

lemma nativeCoreSLPoint_frontier_image :
    nativeCoreSLPoint CS C hC l '' (S.project '' frontier S.domain)=
      frontier (imageDomain l.group (CoreCover.coreDomain Lambda.val.group)) := by
  calc
    _=WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ''
        (nativeSLPlane CS C '' frontier S.domain) := by
      rw [image_image,image_image]
      apply image_congr
      intro z hz
      exact nativeCoreSLPoint_project CS C hC l z
        (by simpa only [(native_domain_closed CS).closure_eq] using (frontier_subset_closure hz))
    _=WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ''
        frontier (CoreCover.coreDomain Lambda.val.group) := by rw [nativeSL_frontier CS C hC]
    _=_ := WP.V5.Stage1.CompactCoreBoundary.projected_frontier_eq l.group _ (lift_core_invariant Lambda l)

end WP.V5.Spectral.NativeCoreFrontierProof
