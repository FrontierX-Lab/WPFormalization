import Papers.WP.Proof.Spectral.Funnel.NativeCoreRouting.BoundaryImages
import Papers.WP.Proof.Spectral.Funnel.NativeCoreRouting.NativeLift
import Papers.WP.Proof.Geometry.ActualPantsSupportIdentification.NativeDouble

/-! OWN consumption on a real routed native model. The source-facing producer
supplies the point/primitive/boundary routes internally. Here the literal SL
wall double and its coherent source lift are also constructed internally, so
no finite area or spin-lift choice is assumed for the full funnel. -/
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
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry WP.External.PantsCluster
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Local WP.V5.Local.Joint

theorem routed_native_nonwaist_fullFilling (B : BorderedGeometry.{u,v})
    (R : BoundaryRealization B) (hRB : B.boundaries=1)
    (Gamma : Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (K : Set ℍ) (hi : Invariant Gamma K) (hc : IsClosed K)
    (hconv : GeodesicallyConvex K) (hgeo : LocallyGeodesicBoundary K)
    (o : ℍ) (ho : o∈interior K) (hB : IsCompact (boundary Gamma K))
    (hf : OrbitSurface.area Gamma (imageDomain Gamma K)≠⊤) :
    let BR := CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf
    let RR := CoreDoubleSeam.boundaryRealization Gamma K hi hc hconv hgeo o ho hB hf
    ∀ (ep : B.curves.Primitive≃BR.curves.Primitive) (fp : B.surface.Point≃ₜ BR.surface.Point),
      (∀ a,BR.curves.trace (ep a)=fp '' B.curves.trace a) →
      (∀ p,p∈intrinsicBoundary B ↔ fp p∈intrinsicBoundary BR) →
      HasPantsTopology BR → BR.boundaries=1 →
      PrimitiveBoundaryClassics BR RR → BorderedLoopStraighteningClassics BR RR →
      PlanarJordanClassics → PlanarRegionClassics → BorderedPeripheralClassics BR RR →
      ∀ (g : B.curves.Primitive) (j : Fin B.boundaries),g≠R.curve j → FullFilling B R g := by
  let BR := CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf
  let RR := CoreDoubleSeam.boundaryRealization Gamma K hi hc hconv hgeo o ho hB hf
  dsimp only
  intro ep fp ht hbdy hp hBR BC LS J PC PP g j hne
  have hBR' : BR.boundaries=1 := hBR
  let jR : Fin BR.boundaries := ⟨0,by rw [hBR'];exact Nat.zero_lt_one⟩
  have hwaist : ep (R.curve j)=RR.curve jR := by
    apply BC.trace_injective
    exact (ht (R.curve j)).trans (one_boundary_trace_image fp hbdy R RR hRB hBR j jR)
  have hneR : ep g≠RR.curve jR := by
    intro he
    apply hne
    exact ep.injective (he.trans hwaist.symm)
  let E := wallEvenSL Gamma K o ho
  let : DiscreteTopology E := wallEvenSL_discrete Gamma K hi hc hconv hgeo o ho
  let : IsCancelSMul E ℍ := wallEvenSL_free Gamma K hi hc hconv hgeo o ho
  let hE := CoreCatalogue.even_finite_area Gamma K hi hc hconv hgeo o ho hf
  let BD := CompleteFiniteType.completeBorderedGeometry E hE
  let ell := sourceMatrixLift BD.surface E rfl
  have hfill : FullFilling BR RR (ep g) :=
    WP.V5.Stage1.PantsSupport.native_double_nonwaist_fullFilling Gamma K hi hc hconv hgeo o ho
      hB hf ell hp hBR BC LS J PC PP (ep g) jR hneR
  have hback : ∀ p,p∈intrinsicBoundary BR ↔ fp.symm p∈intrinsicBoundary B := by
    intro p
    simpa only [fp.apply_symm_apply] using (hbdy (fp.symm p)).symm
  apply fullFilling_of_homeomorph_trace_across fp.symm RR R (fun _=>j) _ (ep g) g _ hfill
  · intro i
    exact one_boundary_trace_image fp.symm hback RR R hBR hRB i j
  · rw [ht g,image_image]
    simp only [fp.symm_apply_apply,Set.image_id']

end WP.V5.Spectral.NativeCoreRouting
