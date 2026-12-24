import Papers.WP.Proof.Spectral.Funnel.NativeCoreRouting.NativeCatalogue
import Papers.WP.Proof.Spectral.Funnel.NativeCoreRouting.NativeFilling
import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.NativeSourcePantsChart
import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.ActualCorePantsTopology

/-! OWN SAME original positive-boundary source application. The point X and
M.realize are retained literally, including every primitive and the WHOLE
closed physical boundary. The real core geometry, marked conjugator, native
catalogue and point maps are supplied internally from the existing source;
no arbitrary numerical (0,2,1) model or desired identification is an input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
universe u v w
open scoped UpperHalfPlane MatrixGroups Topology ENNReal
namespace WP.V5.Spectral.NativeCoreRouting
open Set WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking WP.External.PantsCluster
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry WP.V5.Spectral
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Spectral.NativeActualCoreProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.MarkedTwoCuspProof
open WP.V5.Spectral.NativeCorePI1Proof WP.V5.Spectral.NativeCoreFrontierProof
open WP.V5.Spectral.FunnelCoreAreaProof WP.V5.Spectral.NativePantsBoundaryProof
open WP.V5.Spectral.NativeSLPrimitiveProof WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.V5.Stage1 WP.V5.Task2.CriticalMoving

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hcA : CompleteAmbient A} {B0 : SourceBundle A hcA} {W0 : ClassicalWPSource B0}

/-- A real full-primitive and closed-boundary route from the SAME original
native fibre point to the literal SL wall-double core model. All geometric
witnesses in the conclusion are constructed; no isometry or filling is
inferred from numerical genus/cusp/boundary tags. -/
theorem source_native_two_cusp_core_route (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (hs : WP.Stable 0 3) (x : Fin 1→ℝ) (hx : ∀ i,0<x i)
    (X : G.Moduli 0 3 (carrierBoundaryLengths 2 x)) :
    let Gamma := sourceParabolicAtWaist (x 0) (hx 0)
    let l := literalWaistLift ⟨x 0,hx 0⟩
    let K := CoreCover.coreDomain Gamma.val.group
    letI : DiscreteTopology l.group := twoParabolicSLGroup_discrete _ (source_waist_parameter_gt_two (x 0) (hx 0))
    letI : IsCancelSMul l.group ℍ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two (x 0) (hx 0))
    ∃ (hi : Invariant l.group K) (hc : IsClosed K) (hconv : GeodesicallyConvex K)
      (hgeo : LocallyGeodesicBoundary K) (o : ℍ) (ho : o∈interior K)
      (hB : IsCompact (boundary l.group K))
      (hf : OrbitSurface.area l.group (imageDomain l.group K)≠⊤),
    let BR := CoreDoubleSeam.borderedGeometry l.group K hi hc hconv hgeo o ho hB hf
    let RR := CoreDoubleSeam.boundaryRealization l.group K hi hc hconv hgeo o ho hB hf
    ∃ ep : (M.realize 0 2 1 hs x hx X).model.curves.Primitive ≃ BR.curves.Primitive,
    ∃ fp : (M.realize 0 2 1 hs x hx X).model.surface.Point ≃ₜ BR.surface.Point,
      (∀ a, BR.curves.length (ep a)=(M.realize 0 2 1 hs x hx X).model.curves.length a ∧
        BR.curves.trace (ep a)=fp '' (M.realize 0 2 1 hs x hx X).model.curves.trace a) ∧
      (∀ p,p∈intrinsicBoundary (M.realize 0 2 1 hs x hx X).model ↔ fp p∈intrinsicBoundary BR) ∧
      (∀ a,FullFilling (M.realize 0 2 1 hs x hx X).model (M.realize 0 2 1 hs x hx X).boundary a ↔
        FullFilling BR RR (ep a)) ∧
      HasPantsTopology BR ∧ BR.genus=0 ∧ BR.cusps=2 ∧ BR.boundaries=1 := by
  obtain ⟨rho,rfl⟩ := nativeSourcePoint_surjective D 0 2 1 hs x hx X
  let Gamma := sourceParabolicAtWaist (x 0) (hx 0)
  let l := literalWaistLift ⟨x 0,hx 0⟩
  let K := CoreCover.coreDomain Gamma.val.group
  let : IsCancelSMul Gamma.val.group ℍ :=
    parabolicSurfaceGroup_free _ (source_waist_parameter_gt_two (x 0) (hx 0))
  let : DiscreteTopology l.group := twoParabolicSLGroup_discrete _
    (source_waist_parameter_gt_two (x 0) (hx 0))
  let : IsCancelSMul l.group ℍ := twoParabolicSLGroup_free _
    (source_waist_parameter_gt_two (x 0) (hx 0))
  let hi := lift_core_invariant Gamma l
  let hc := CoreCover.coreDomain_closed Gamma.val.group
  let hconv := CoreCover.coreDomain_convex Gamma.val.group
  have hgeom := StrongFGCore.Classical.finitelyGenerated_core_geometry Gamma.val.group l
    (sourceParabolicAtWaist_fg (x 0) (hx 0)) (sourceParabolicAtWaist_noncyclic (x 0) (hx 0))
  obtain ⟨o,ho⟩ := hgeom.1
  let hgeo := hgeom.2.1
  let hf := hgeom.2.2.1
  let hB := CompactCoreBoundary.boundary_compact_of_projected_frontier l.group K hi hc hgeom.2.2.2
  have hCusps : Nat.card (ParabolicCuspClass l.group)=2 :=
    actual_funnel_cuspClass_card _ _ (W0.typeData 0 3 hs).pants x hx rho
  have hBoundary : Nat.card (BoundaryPrimitiveClass l.group K)=1 :=
    native_two_cusp_boundaryClass_card D M N hs x hx (nativeSourcePoint D 0 2 1 hs x hx rho)
  have hArea : OrbitSurface.area l.group (imageDomain l.group K)=ENNReal.ofReal (2*Real.pi) :=
    actual_SL_funnel_core_area D M N hs x hx (nativeSourcePoint D 0 2 1 hs x hx rho)
  obtain ⟨C,hC,_⟩ := marked_two_cusp_conjugacy _ _ (W0.typeData 0 3 hs).pants x hx rho
  let CS := N.core 0 2 1 hs x hx rho
  let ep := nativeToOriginalPrimitive (nativeAt D M 0 2 1 hs x hx rho).model.curves
    CS C hC l hi hc hconv hgeo o ho hB hf
  let fp := nativeToOriginalCore CS C hC l hi hc hconv hgeo o ho hB hf
  have htypes := actual_core_factory_genus_zero l.group K hi hc hconv hgeo o ho hB hf
    hCusps hBoundary hArea
  have hRB : (nativeAt D M 0 2 1 hs x hx rho).model.boundaries=1 := by
    have h := Fintype.card_congr (nativeAt D M 0 2 1 hs x hx rho).boundaryIndex
    rw [Fintype.card_fin,Fintype.card_fin] at h
    exact h.symm
  refine ⟨hi,hc,hconv,hgeo,o,ho,hB,hf,ep,fp,?_,?_,?_,?_,?_⟩
  · intro a
    exact ⟨nativeToOriginalPrimitive_length _ CS C hC l hi hc hconv hgeo o ho hB hf a,
      nativeToOriginalPrimitive_trace _ CS C hC l hi hc hconv hgeo o ho hB hf a⟩
  · exact nativeToOriginalCore_boundary CS C hC l hi hc hconv hgeo o ho hB hf
  · exact fullFilling_iff_of_routes ep fp
      (nativeToOriginalPrimitive_trace _ CS C hC l hi hc hconv hgeo o ho hB hf)
      (nativeToOriginalCore_boundary CS C hC l hi hc hconv hgeo o ho hB hf)
      (nativeAt D M 0 2 1 hs x hx rho).boundary _ hRB htypes.2.2
  · exact WP.V5.Spectral.NativePantsTopologyProof.actual_core_hasPantsTopology l.group K
      hi hc hconv hgeo o ho hB hf hCusps hBoundary hArea
  · exact htypes

/-- SAME original M.realize nonwaist filling. The actual core and all point,
primitive and closed-boundary identifications are produced internally. Only
old ordinary geodesic/planar data on that SAME produced core remain explicit;
there is no paper filling, group identity or statistical premise. -/
theorem source_native_two_cusp_nonwaist_fullFilling (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (hs : WP.Stable 0 3) (x : Fin 1→ℝ) (hx : ∀ i,0<x i)
    (X : G.Moduli 0 3 (carrierBoundaryLengths 2 x)) :
    let Gamma := sourceParabolicAtWaist (x 0) (hx 0)
    let l := literalWaistLift ⟨x 0,hx 0⟩
    let K := CoreCover.coreDomain Gamma.val.group
    letI : DiscreteTopology l.group := twoParabolicSLGroup_discrete _ (source_waist_parameter_gt_two (x 0) (hx 0))
    letI : IsCancelSMul l.group ℍ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two (x 0) (hx 0))
    ∃ (hi : Invariant l.group K) (hc : IsClosed K) (hconv : GeodesicallyConvex K)
      (hgeo : LocallyGeodesicBoundary K) (o : ℍ) (ho : o∈interior K)
      (hB : IsCompact (boundary l.group K))
      (hf : OrbitSurface.area l.group (imageDomain l.group K)≠⊤),
    let BR := CoreDoubleSeam.borderedGeometry l.group K hi hc hconv hgeo o ho hB hf
    let RR := CoreDoubleSeam.boundaryRealization l.group K hi hc hconv hgeo o ho hB hf
    PrimitiveBoundaryClassics BR RR → BorderedLoopStraighteningClassics BR RR →
    PlanarJordanClassics → PlanarRegionClassics → BorderedPeripheralClassics BR RR →
    ∀ (g : (M.realize 0 2 1 hs x hx X).model.curves.Primitive)
      (j : Fin (M.realize 0 2 1 hs x hx X).model.boundaries),
      g≠(M.realize 0 2 1 hs x hx X).boundary.curve j →
      FullFilling (M.realize 0 2 1 hs x hx X).model (M.realize 0 2 1 hs x hx X).boundary g := by
  let Gamma := sourceParabolicAtWaist (x 0) (hx 0)
  let l := literalWaistLift ⟨x 0,hx 0⟩
  let K := CoreCover.coreDomain Gamma.val.group
  let : DiscreteTopology l.group := twoParabolicSLGroup_discrete _
    (source_waist_parameter_gt_two (x 0) (hx 0))
  let : IsCancelSMul l.group ℍ := twoParabolicSLGroup_free _
    (source_waist_parameter_gt_two (x 0) (hx 0))
  obtain ⟨hi,hc,hconv,hgeo,o,ho,hB,hf,ep,fp,htrace,hboundary,_hfill,hp,hgen,hcusp,hbd⟩ :=
    source_native_two_cusp_core_route D M N hs x hx X
  refine ⟨hi,hc,hconv,hgeo,o,ho,hB,hf,?_⟩
  intro BR RR BC LS J PC PP g j hne
  have hRB : (M.realize 0 2 1 hs x hx X).model.boundaries=1 := by
    have h := Fintype.card_congr (M.realize 0 2 1 hs x hx X).boundaryIndex
    rw [Fintype.card_fin,Fintype.card_fin] at h
    exact h.symm
  exact routed_native_nonwaist_fullFilling (M.realize 0 2 1 hs x hx X).model
    (M.realize 0 2 1 hs x hx X).boundary hRB l.group K hi hc hconv hgeo o ho hB hf ep fp
    (fun a=>(htrace a).2) hboundary hp hbd BC LS J PC PP g j hne

end WP.V5.Spectral.NativeCoreRouting
