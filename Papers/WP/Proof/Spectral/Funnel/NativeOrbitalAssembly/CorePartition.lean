import Papers.WP.Proof.Spectral.Funnel.NativeCoreRouting.SourceNative
import Papers.WP.Proof.Spectral.Funnel.WaistFillingComplement.Complete

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open scoped UpperHalfPlane MatrixGroups Topology ENNReal
namespace WP.V5.Spectral.NativeFullAssembly
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.External.HyperbolicPacking WP.V5.Stage1 WP.V5.Local WP.V5.Local.Joint
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry WP.External.PantsCluster
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Spectral.NativeCoreRouting WP.V5.Spectral.NativeSLPrimitiveProof
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next

/-- Only ordinary geodesic/peripheral data on the literal fixed physical core.
Raw geometry witnesses stay explicit: no choose of an admitted/external proof
is embedded in this TYPE, and no filling/statistic conclusion is a field. -/
def CoreGeodesicBackground (s : Next.Waist) : Prop :=
  let Gamma := sourceParabolicAtWaist s.val s.property
  let l := literalWaistLift s
  let K := CoreCover.coreDomain Gamma.val.group
  letI : DiscreteTopology l.group := twoParabolicSLGroup_discrete _
    (source_waist_parameter_gt_two s.val s.property)
  letI : IsCancelSMul l.group ℍ := twoParabolicSLGroup_free _
    (source_waist_parameter_gt_two s.val s.property)
  ∀ (hi : Invariant l.group K) (hc : IsClosed K) (hconv : GeodesicallyConvex K)
    (hgeo : LocallyGeodesicBoundary K) (o : ℍ) (ho : o∈interior K)
    (hB : IsCompact (boundary l.group K))
    (hf : OrbitSurface.area l.group (imageDomain l.group K)≠⊤),
  let BR := CoreDoubleSeam.borderedGeometry l.group K hi hc hconv hgeo o ho hB hf
  let RR := CoreDoubleSeam.boundaryRealization l.group K hi hc hconv hgeo o ho hB hf
  PrimitiveBoundaryClassics BR RR ∧ BorderedLoopStraighteningClassics BR RR ∧
    BorderedPeripheralClassics BR RR

/-- The literal finite wall double supplies the actual supporting piece and
its true region/boundary data. The full funnel is never declared finite area. -/
theorem core_filling_plus_waist_eq_full_orbital
    (Gamma : Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (K : Set ℍ) (hi : Invariant Gamma K) (hc : IsClosed K)
    (hconv : GeodesicallyConvex K) (hgeo : LocallyGeodesicBoundary K)
    (o : ℍ) (ho : o∈interior K) (hB : IsCompact (boundary Gamma K))
    (hf : OrbitSurface.area Gamma (imageDomain Gamma K)≠⊤) :
    let BR := CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf
    let RR := CoreDoubleSeam.boundaryRealization Gamma K hi hc hconv hgeo o ho hB hf
    HasPantsTopology BR → BR.boundaries=1 →
    PrimitiveBoundaryClassics BR RR → BorderedLoopStraighteningClassics BR RR →
    PlanarJordanClassics → PlanarRegionClassics → BorderedPeripheralClassics BR RR →
    ∀(j:Fin BR.boundaries)(f:ℝ→ℝ)(T:ℝ), (∀x,T < |x|→f x=0) →
      (∑g∈(BR.curves.short T).filter (FullFilling BR RR),
        repeatedOrbitalTerm f T (BR.curves.length g))+
      (∑'k:ℕ,BR.curves.length (RR.curve j)*f (((k+1:ℕ):ℝ)*BR.curves.length (RR.curve j))/
        Real.sinh (((k+1:ℕ):ℝ)*BR.curves.length (RR.curve j)/2))=
      nativeFullOrbital BR.curves f T := by
  let := wallEvenSL_discrete Gamma K hi hc hconv hgeo o ho
  let := wallEvenSL_free Gamma K hi hc hconv hgeo o ho
  dsimp only
  intro hp hb BC LS J PC PP j f T hcut
  let E := wallEvenSL Gamma K o ho
  let hE := CoreCatalogue.even_finite_area Gamma K hi hc hconv hgeo o ho hf
  let BD := CompleteFiniteType.completeBorderedGeometry E hE
  let ell := sourceMatrixLift BD.surface E rfl
  let F := CoreDoubleSeam.seamClasses Gamma K hi hc hconv hgeo o ho hB
  let hO := CoreDoubleSeam.interior_subset_cutOpen Gamma K hi hc hconv hgeo o ho hB ho
  let hS := CoreDoubleSeam.seamClasses_simple Gamma K hi hc hconv hgeo o ho hB
  let hD := CoreDoubleSeam.seamClasses_disjoint Gamma K hi hc hconv hgeo o ho hB
  let PR := FiniteCut.IntrinsicBoundary.intrinsicPiece E F o hO hE hS hD
  exact WP.V5.Spectral.WaistComplement.actual_filling_plus_full_waist_eq_full_orbital
    BD rfl ell PR (FiniteCut.RegionCompletion.intrinsicRegionData E F o hO hS hD hE)
    (FiniteCut.IntrinsicBoundary.intrinsicBoundaryData E F o hO hE hS hD)
    hp hb BC LS J PC PP j f T hcut

end WP.V5.Spectral.NativeFullAssembly
