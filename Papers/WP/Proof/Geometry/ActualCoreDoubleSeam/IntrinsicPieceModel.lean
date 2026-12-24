import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Factories
import Papers.WP.Proof.Topology.ActualFiniteCutOriginalIntrinsicPiece

/-! The complete model and normal factory data of the SAME literal seam piece.
No new model definition or external physical-slot identification is introduced. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.NativeDoubleCut
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicCusps

/-- The actual finite-seam intrinsic piece has the FULL original factory model,
its actual cusp/boundary counts and the same normal boundary/doubling records.
The boundary record here is the factory's own record,not external slot labels. -/
theorem intrinsic_piece_model_data
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (K : Set ℍ) (hi : Invariant Γ K) (hc : IsClosed K)
    (hconv : GeodesicallyConvex K) (hgeo : LocallyGeodesicBoundary K)
    (o : ℍ) (ho : o ∈ interior K) (hB : IsCompact (boundary Γ K))
    (hf : OrbitSurface.area Γ (imageDomain Γ K) ≠ ⊤) :
    let E := wallEvenSL Γ K o ho
    letI := wallEvenSL_discrete Γ K hi hc hconv hgeo o ho
    letI := wallEvenSL_free Γ K hi hc hconv hgeo o ho
    let F := CoreDoubleSeam.seamClasses Γ K hi hc hconv hgeo o ho hB
    let hO := CoreDoubleSeam.interior_subset_cutOpen Γ K hi hc hconv hgeo o ho hB ho
    let hE := CoreCatalogue.even_finite_area Γ K hi hc hconv hgeo o ho hf
    let hS := CoreDoubleSeam.seamClasses_simple Γ K hi hc hconv hgeo o ho hB
    let hD := CoreDoubleSeam.seamClasses_disjoint Γ K hi hc hconv hgeo o ho hB
    let B_D := CompleteFiniteType.completeBorderedGeometry E hE
    let P_R : IntrinsicPiece B_D := FiniteCut.IntrinsicBoundary.intrinsicPiece E F o hO hE hS hD
    P_R.model = CoreDoubleSeam.borderedGeometry Γ K hi hc hconv hgeo o ho hB hf ∧
      P_R.model.cusps = Nat.card (ParabolicCuspClass Γ) ∧
      P_R.model.boundaries = Nat.card (ConnectedComponents (boundary Γ K)) ∧
      P_R.boundary = CoreDoubleSeam.boundaryRealization Γ K hi hc hconv hgeo o ho hB hf ∧
      P_R.double = CoreDoubleSeam.doublingClassics Γ K hi hc hconv hgeo o ho hB hf := by
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · exact CoreDoubleSeam.borderedGeometry_cusps Γ K hi hc hconv hgeo o ho hB hf
  · exact CoreDoubleSeam.borderedGeometry_boundaries Γ K hi hc hconv hgeo o ho hB hf

end WP.V5.Stage1.NativeDoubleCut
