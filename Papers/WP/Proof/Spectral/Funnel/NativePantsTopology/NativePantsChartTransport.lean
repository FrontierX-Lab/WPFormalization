import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.SurfaceBoundaryTransport
import Papers.WP.Proof.Spectral.Funnel.NativeFrontier.NativeCoreFrontier
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Spectral.NativePantsBoundaryProof
open Set WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.PantsCluster
open WP.V5.Spectral.NativeCorePI1Proof WP.V5.Spectral.NativeCoreFrontierProof
open WP.V5.Spectral.NativeSLPrimitiveProof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain PrimitiveAxisBridge

lemma native_core_boundary_iff {S : QuotientSurface.{u}} {Gamma Lambda : SurfaceGroup}
    (CS : CoreCoordinateRealization S Gamma) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (l : SL2Lift Lambda.val.group) (p : S.Point) :
    p ∈ S.project '' frontier S.domain ↔
      nativeCoreSLHomeomorph CS C hC l p ∈ boundary l.group (CoreCover.coreDomain Lambda.val.group) := by
  have he := nativeCoreSLPoint_frontier_image CS C hC l
  constructor
  · intro hp
    change nativeCoreSLPoint CS C hC l p ∈ frontier (imageDomain l.group (CoreCover.coreDomain Lambda.val.group))
    rw [←he]
    exact ⟨p,hp,rfl⟩
  · intro hp
    change nativeCoreSLPoint CS C hC l p ∈ frontier (imageDomain l.group (CoreCover.coreDomain Lambda.val.group)) at hp
    rw [←he] at hp
    obtain ⟨q,hq,hqp⟩ := hp
    have heq : nativeCoreSLHomeomorph CS C hC l q=nativeCoreSLHomeomorph CS C hC l p := Subtype.ext hqp
    exact (nativeCoreSLHomeomorph CS C hC l).injective heq ▸ hq

/-- The source-facing application uses this opaque proved lemma, so the
enormous concrete finite-seam record need not repeatedly unfold in its proof. -/
theorem native_pants_chart_transport {S : BorderedGeometry.{u,v}} {Gamma Lambda : SurfaceGroup}
    (CS : CoreCoordinateRealization S.surface Gamma) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (l : SL2Lift Lambda.val.group) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hi : Invariant l.group (CoreCover.coreDomain Lambda.val.group))
    (hclosed : IsClosed (CoreCover.coreDomain Lambda.val.group))
    (hconv : GeodesicallyConvex (CoreCover.coreDomain Lambda.val.group))
    (hI : (interior (CoreCover.coreDomain Lambda.val.group)).Nonempty)
    (hgeo : LocallyGeodesicBoundary (CoreCover.coreDomain Lambda.val.group))
    (hf : OrbitSurface.area l.group (imageDomain l.group (CoreCover.coreDomain Lambda.val.group))≠⊤)
    (B : BorderedGeometry.{0,0})
    (hS : B.surface=quotientSurface l.group (CoreCover.coreDomain Lambda.val.group)
      hi hclosed hconv hI hgeo hf)
    (physical : StandardPantsBoundaryComponent) (E : B.surface.Point ≃ₜ RetainedPants physical)
    (hphysical : ∀ p, p ∈ intrinsicBoundary B ↔ (E p).val ∈ StandardPantsBoundary) :
    ∃ e' : S.surface.Point ≃ₜ RetainedPants physical,
      (∀ p, p ∈ intrinsicBoundary S ↔ (e' p).val ∈ StandardPantsBoundary) ∧
      (HasPantsTopology S ↔ RetainedPantsBoundaryChart physical) := by
  let f := surfacePointHomeomorph hS
  let e := nativeCoreSLHomeomorph CS C hC l
  let e' := e.trans (f.symm.trans E)
  have hboundary : ∀ p, p ∈ intrinsicBoundary S ↔ (e' p).val ∈ StandardPantsBoundary := by
    intro p
    have hfirst := native_core_boundary_iff CS C hC l p
    have hsecond := surfacePointHomeomorph_boundary hS (f.symm (e p))
    change f.symm (e p) ∈ intrinsicBoundary B ↔
      f (f.symm (e p)) ∈ (quotientSurface l.group (CoreCover.coreDomain Lambda.val.group)
        hi hclosed hconv hI hgeo hf).project '' frontier (CoreCover.coreDomain Lambda.val.group) at hsecond
    rw [f.apply_symm_apply] at hsecond
    have hthird := quotient_surface_boundary_iff l.group (CoreCover.coreDomain Lambda.val.group)
      hi hclosed hconv hI hgeo hf (e p)
    exact hfirst.trans ((hsecond.trans hthird).symm.trans (hphysical (f.symm (e p))))
  exact ⟨e',hboundary,hasPantsTopology_iff_retainedChart S physical e' hboundary⟩

end WP.V5.Spectral.NativePantsBoundaryProof

