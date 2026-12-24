import Papers.WP.Proof.Geometry.ActualFiniteCutFullBoundary
import Papers.WP.Proof.Geometry.ActualNativeParabolicCusp.EndEmbedding

/-! The literal actual finite-cut core sits as its closed subspace in the
complete subgroup quotient. Every area/trace equation below is derived on
that actual map; complete subgroup quotient finiteness is never assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.FiniteCutCusp
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortFullFillingGeometry WP.V5.Stage1.NativeCusp
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
variable (Delta:Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
  (hf:OrbitSurface.area Delta univ≠⊤) (F:Finset (Classes.Primitive Delta))
  (hs:∀a∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta a).axis)
    (Ico 0 (Classes.length Delta a)))
  (hd:∀a∈F,∀b∈F,a≠b→Disjoint (Classes.trace Delta a) (Classes.trace Delta b))
  (z:ℍ) (hz:z∈cutOpen Delta F)

/-- Genuine core-to-complete-quotient inclusion, forgetting only the
closed imageDomain subtype, with the inherited actual metric. -/
def fullOrbit : C(((OriginalBD.borderedGeometry Delta F z hz hf hs hd)).surface.Point,OrbitSurface (pieceGroup Delta F z)):=⟨Subtype.val,continuous_subtype_val⟩

theorem fullOrbit_isometry : Isometry (fullOrbit Delta hf F hs hd z hz):=
  Isometry.of_dist_eq (fun _ _=>rfl)

theorem fullOrbit_closedEmbedding : IsClosedEmbedding (fullOrbit Delta hf F hs hd z hz):=
  (imageDomain_closed (pieceGroup Delta F z) (pieceDomain Delta F z) (pieceDomain_invariant Delta F z) (pieceDomain_closed Delta F z)).isClosedEmbedding_subtypeVal

theorem fullOrbit_area (S:Set ((OriginalBD.borderedGeometry Delta F z hz hf hs hd)).surface.Point) :
    ((OriginalBD.borderedGeometry Delta F z hz hf hs hd)).surface.area S=OrbitSurface.area (pieceGroup Delta F z) (fullOrbit Delta hf F hs hd z hz '' S):=
  canonicalArea_apply (pieceGroup Delta F z) (pieceDomain Delta F z) (pieceDomain_invariant Delta F z) (pieceDomain_closed Delta F z) S

theorem fullOrbit_trace (beta:((OriginalBD.borderedGeometry Delta F z hz hf hs hd)).curves.Primitive) :
    fullOrbit Delta hf F hs hd z hz '' ((OriginalBD.borderedGeometry Delta F z hz hf hs hd)).curves.trace beta=Classes.trace (pieceGroup Delta F z) beta:=
  finiteCutPrimitiveGeometry_trace_values Delta hf F hs hd z hz beta

/-- A source whole cylinder is genuinely open in the actual complete
quotient by the already proved cylinder IOD composition. -/
theorem fullOrbit_cylinder_open (C:Set ((OriginalBD.borderedGeometry Delta F z hz hf hs hd)).surface.Point) (e:(LoopCircle×ℝ)≃ₜC) :
    IsOpenMap (fun p:C=>fullOrbit Delta hf F hs hd z hz p.val):=by
  let : ChartedSpace (ℝ×ℝ) ℂ:=Complex.equivRealProdCLM.symm.toHomeomorph.chartedSpace
  let : ChartedSpace (ℝ×ℝ) (OrbitSurface (pieceGroup Delta F z)):=ChartedSpace.comp (ℝ×ℝ) ℂ (OrbitSurface (pieceGroup Delta F z))
  exact cylinder_inclusion_isOpenMap e _
    ((fullOrbit Delta hf F hs hd z hz).continuous.comp continuous_subtype_val)
    ((fullOrbit_isometry Delta hf F hs hd z hz).injective.comp Subtype.val_injective)

end WP.V5.FiniteCutCusp
