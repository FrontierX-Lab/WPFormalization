import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.NativePantsChartTransport
import Papers.WP.Proof.Spectral.Funnel.CoreArea.ActualFunnelCoreArea
import Papers.WP.Proof.Spectral.Funnel.NativeFrontier.NativeTwoCuspFrontier
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.FunnelActualCuspCount

/-! SAME original native021 source, full boundary-aware chart reduction.
No HasPantsTopology or single-trace filling/surjectivity premise is added. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
universe u v w
open scoped UpperHalfPlane MatrixGroups Topology ENNReal
namespace WP.V5.Spectral.NativePantsBoundaryProof
open Set WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking WP.External.PantsCluster
open WP.External.ShortFillingGeometry WP.V5.Spectral
open WP.V5.Spectral.NativeActualCoreProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.MarkedTwoCuspProof
open WP.V5.Spectral.NativeCorePI1Proof WP.V5.Spectral.NativeCoreFrontierProof
open WP.V5.Spectral.FunnelCoreAreaProof
open WP.V5.Spectral.NativeSLPrimitiveProof WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.V5.Stage1
open WP.V5.Task2.CriticalMoving

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

theorem native_two_cusp_pants_boundary_reduction (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (hs : WP.Stable 0 3) (x : Fin 1→ℝ) (hx : ∀ i,0<x i)
    (X : G.Moduli 0 3 (carrierBoundaryLengths 2 x)) :
    ∃ physical : StandardPantsBoundaryComponent,
    ∃ E : (M.realize 0 2 1 hs x hx X).model.surface.Point ≃ₜ RetainedPants physical,
      (∀ p, p ∈ intrinsicBoundary (M.realize 0 2 1 hs x hx X).model ↔
        (E p).val ∈ StandardPantsBoundary) ∧
      (HasPantsTopology (M.realize 0 2 1 hs x hx X).model ↔ RetainedPantsBoundaryChart physical) := by
  obtain ⟨rho,rfl⟩ := nativeSourcePoint_surjective D 0 2 1 hs x hx X
  let Gamma := sourceParabolicAtWaist (x 0) (hx 0)
  let l := literalWaistLift ⟨x 0,hx 0⟩
  let K := CoreCover.coreDomain Gamma.val.group
  let hi := lift_core_invariant Gamma l
  let : IsCancelSMul Gamma.val.group ℍ :=
    parabolicSurfaceGroup_free _ (source_waist_parameter_gt_two (x 0) (hx 0))
  let : DiscreteTopology l.group := twoParabolicSLGroup_discrete _
    (source_waist_parameter_gt_two (x 0) (hx 0))
  let : IsCancelSMul l.group ℍ := twoParabolicSLGroup_free _
    (source_waist_parameter_gt_two (x 0) (hx 0))
  have hgeom := WP.V5.Stage1.StrongFGCore.Classical.finitelyGenerated_core_geometry
    Gamma.val.group l (sourceParabolicAtWaist_fg (x 0) (hx 0))
    (sourceParabolicAtWaist_noncyclic (x 0) (hx 0))
  obtain ⟨o,ho⟩ := hgeom.1
  let hclosed := CoreCover.coreDomain_closed Gamma.val.group
  let hconv := CoreCover.coreDomain_convex Gamma.val.group
  let hgeo := hgeom.2.1
  let hf := hgeom.2.2.1
  let hB := CompactCoreBoundary.boundary_compact_of_projected_frontier
    l.group K hi hclosed hgeom.2.2.2
  have hCusps : Nat.card (ParabolicCuspClass l.group)=2 :=
    actual_funnel_cuspClass_card _ _ (W0.typeData 0 3 hs).pants x hx rho
  have hBoundary : Nat.card (BoundaryPrimitiveClass l.group K)=1 :=
    native_two_cusp_boundaryClass_card D M N hs x hx (nativeSourcePoint D 0 2 1 hs x hx rho)
  have hArea : OrbitSurface.area l.group (imageDomain l.group K)=ENNReal.ofReal (2*Real.pi) :=
    actual_SL_funnel_core_area D M N hs x hx (nativeSourcePoint D 0 2 1 hs x hx rho)
  let B := CoreDoubleSeam.borderedGeometry l.group K hi hclosed hconv hgeo o ho hB hf
  obtain ⟨physical,E,hphysical,_hiff⟩ := actual_core_pants_boundary_chart l.group K hi hclosed hconv
    hgeo o ho hB hf hCusps hBoundary hArea
  let hS := CoreDoubleSeam.borderedGeometry_surface l.group K hi hclosed hconv hgeo o ho hB hf
  obtain ⟨C,hC,_⟩ := marked_two_cusp_conjugacy _ _ (W0.typeData 0 3 hs).pants x hx rho
  let CS := N.core 0 2 1 hs x hx rho
  obtain ⟨e,hboundary,hiff⟩ := native_pants_chart_transport CS C hC l hi hclosed hconv ⟨o,ho⟩
    hgeo hf B hS physical E hphysical
  exact ⟨physical,e,hboundary,hiff⟩

end WP.V5.Spectral.NativePantsBoundaryProof
