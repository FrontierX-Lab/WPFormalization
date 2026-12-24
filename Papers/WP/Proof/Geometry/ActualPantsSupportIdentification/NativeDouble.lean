import Papers.WP.Proof.Geometry.ActualPantsSupportIdentification.NonwaistFilling
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.IntrinsicPieceModel
import Papers.WP.Proof.Topology.ActualFiniteCutCanonicalRegion

/-! OWN actual finite-double application. The complete finite-area ambient
is the wall double, NOT the generally infinite-area full funnel quotient.
The same seam piece has the FULL original core B/D/boundary records by rfl.
All normal domain, basepoint, compact physical boundary and finite core-area
conditions are retained, and no group/model/filling identity is a premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.PantsSupport
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.PantsCluster
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Local WP.V5.Local.Joint

/-- The original SAME closed core model has literal nonwaist FullFilling.
The real ambient used for the proof is its complete finite-area wall double;
finite area of the core is never asserted for the full Gamma quotient. -/
theorem native_double_nonwaist_fullFilling
    (Gamma : Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (K : Set ℍ) (hi : Invariant Gamma K) (hc : IsClosed K)
    (hconv : GeodesicallyConvex K) (hgeo : LocallyGeodesicBoundary K)
    (o : ℍ) (ho : o ∈ interior K) (hB : IsCompact (boundary Gamma K))
    (hf : OrbitSurface.area Gamma (imageDomain Gamma K) ≠ ⊤) :
    let E := wallEvenSL Gamma K o ho
    let := wallEvenSL_discrete Gamma K hi hc hconv hgeo o ho
    let := wallEvenSL_free Gamma K hi hc hconv hgeo o ho
    let F := CoreDoubleSeam.seamClasses Gamma K hi hc hconv hgeo o ho hB
    let hO := CoreDoubleSeam.interior_subset_cutOpen Gamma K hi hc hconv hgeo o ho hB ho
    let hE := CoreCatalogue.even_finite_area Gamma K hi hc hconv hgeo o ho hf
    let hS := CoreDoubleSeam.seamClasses_simple Gamma K hi hc hconv hgeo o ho hB
    let hD := CoreDoubleSeam.seamClasses_disjoint Gamma K hi hc hconv hgeo o ho hB
    let B_D := CompleteFiniteType.completeBorderedGeometry E hE
    let P_R := FiniteCut.IntrinsicBoundary.intrinsicPiece E F o hO hE hS hD
    let B_R := CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf
    let R_R := CoreDoubleSeam.boundaryRealization Gamma K hi hc hconv hgeo o ho hB hf
    ∀ (_l : SL2Lift (sourceDeck B_D.surface))
      (_hp : HasPantsTopology B_R) (_hb : B_R.boundaries = 1)
      (_BC : PrimitiveBoundaryClassics B_R R_R)
      (_LS : BorderedLoopStraighteningClassics B_R R_R)
      (_J : PlanarJordanClassics) (_PC : PlanarRegionClassics)
      (_PP : BorderedPeripheralClassics B_R R_R)
      (g : B_R.curves.Primitive) (j : Fin B_R.boundaries),
      g ≠ R_R.curve j → FullFilling P_R.model P_R.boundary g := by
  let := wallEvenSL_discrete Gamma K hi hc hconv hgeo o ho
  let := wallEvenSL_free Gamma K hi hc hconv hgeo o ho
  dsimp only
  intro l hp hb BC LS J PC PP g j hne
  apply actual_pants_nonwaist_fullFilling _ rfl l
  · exact FiniteCut.RegionCompletion.intrinsicRegionData _ _ _ _ _ _ _
  · exact FiniteCut.IntrinsicBoundary.intrinsicBoundaryData _ _ _ _ _ _ _
  · exact hp
  · exact hb
  · exact BC
  · exact LS
  · exact J
  · exact PC
  · exact PP
  · exact hne

end WP.V5.Stage1.PantsSupport
