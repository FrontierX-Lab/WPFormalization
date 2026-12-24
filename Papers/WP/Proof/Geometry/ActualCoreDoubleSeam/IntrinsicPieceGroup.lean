import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Factories
import Papers.WP.Proof.Topology.ActualFiniteCutOriginalIntrinsicPiece

/-! The first actual native-core / finite-double bridge. The wall double,
its finite seam,base point and original intrinsic piece are fixed literally.
No arbitrary chosen coherent SL lift is identified with this matrix group. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.NativeDoubleCut
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge WP.External.ShortFillingGeometry

/-- The SAME finite seam in the actual finite-area double recovers the original
matrix subgroup,its actual deck-isometry image andits original closed domain.
No group/domain identity orisometry is supplied as a premise. -/
theorem intrinsic_piece_group_domain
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
    FiniteCut.pieceGroup E F o = Γ ∧
      P_R.model.surface.Γ = DeckGroup Γ ∧ P_R.model.surface.domain = K := by
  let := wallEvenSL_discrete Γ K hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ K hi hc hconv hgeo o ho
  change FiniteCut.pieceGroup (wallEvenSL Γ K o ho)
      (CoreDoubleSeam.seamClasses Γ K hi hc hconv hgeo o ho hB) o = Γ ∧
    (CoreDoubleSeam.borderedGeometry Γ K hi hc hconv hgeo o ho hB hf).surface.Γ =
      DeckGroup Γ ∧
    (CoreDoubleSeam.borderedGeometry Γ K hi hc hconv hgeo o ho hB hf).surface.domain = K
  refine ⟨CoreDoubleSeam.pieceGroup_eq Γ K hi hc hconv hgeo o ho hB, ?_, ?_⟩
  · rw [CoreDoubleSeam.borderedGeometry_surface Γ K hi hc hconv hgeo o ho hB hf]
    rfl
  · rw [CoreDoubleSeam.borderedGeometry_surface Γ K hi hc hconv hgeo o ho hB hf]
    rfl

end WP.V5.Stage1.NativeDoubleCut
