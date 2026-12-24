import Papers.WP.Proof.Spectral.Huang.ActualJointKernel.Catalogue
import Papers.WP.Proof.Local.TwoRootPhysicalEdges.Volume

/-! One literal physical edge reindexing carries both root catalogues.
All seam/loop germs move together and the full volume occurs once. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHJointKernel
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton
open WP.V5.CutEdgeReindex WP.V5.Stage1.PairEdges WP.V5.OrbitalSlotAverage
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- Genuine complete root-slot transport for a physical edge equivalence,
including the empty-boundary branch and zero WP volume. -/
theorem edgePullback_root_weight {n r s:ℕ} (D:MulticurveCutData n s)
    (e:Fin r≃Fin s) (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (c:Fin D.components) (y:PositiveLengths s) (f:ℝ→ℝ) (T B:ℝ)
    (hf:HuangTest f T B):
    (edgePullback D e).volumeProduct G (y.val∘e)*
      rootAverage M (edgePullback D e) (edgePullback_stable D e st) c
        (positiveLengthEquiv e y) f T=
      D.volumeProduct G y.val*rootAverage M D st c y f T:=by
  let side:CarrierSide (edgePullback D e) c≃CarrierSide D c:=
    (halfSideEquiv e).subtypeEquiv (by intro z;rfl)
  have hcard:Fintype.card (CarrierSide (edgePullback D e) c)=Fintype.card (CarrierSide D c):=
    Fintype.card_congr side
  have hV:=edgePullback_volume_product G D e st y.val (fun i=>(y.property i).le)
  by_cases hk:0<Fintype.card (CarrierSide D c)
  · let k:=Fintype.card (CarrierSide D c)
    let L:Fin k≃CarrierSide D c:=(Fintype.equivFin _).symm
    let L':Fin k≃CarrierSide (edgePullback D e) c:=L.trans side.symm
    have h0:=root_volume_average_lab W0 Slices M N (edgePullback D e)
      (edgePullback_stable D e st) c k L' hk (positiveLengthEquiv e y) f T B hf
    have h1:=root_volume_average_lab W0 Slices M N D st c k L hk y f T B hf
    have hvec:(fun i=>(positiveLengthEquiv e y).val (edgeOf (edgePullback D e) c L' i))=
        (fun i=>y.val (edgeOf D c L i)):=by
      funext i
      change y.val (e (e.symm (L i).val.1))=_
      rw [Equiv.apply_symm_apply]
      rfl
    have hF:=WP.V5.OrbitalClass.fibre_type_congr M
      ((edgePullback D e).genus c) (D.genus c)
      (cuspCount (edgePullback D e) c) (cuspCount D c) k rfl rfl
      (carrier_boundaryCount (edgePullback D e) c L' ▸edgePullback_stable D e st c)
      (carrier_boundaryCount D c L ▸st c) _ _ hvec f T
    change (edgePullback D e).volumeProduct G (y.val∘e)*_=_ at h0
    change (edgePullback D e).volumeProduct G (positiveLengthEquiv e y).val=D.volumeProduct G y.val at hV
    rw [h0,hV,hF]
    exact h1.symm
  · have hk':¬0<Fintype.card (CarrierSide (edgePullback D e) c):=by rwa [hcard]
    simp only [rootAverage,dite_eq_right hk,dite_eq_right hk',mul_zero]

include W0 Slices N in
/-- Physical reindexing of TWO actual weighted averages, with FULLV once.
No positive-mass cancellation or arbitrary moduli selector is used. -/
theorem edgePullback_pair_weight {n r s:ℕ} (D:MulticurveCutData n s)
    (e:Fin r≃Fin s) (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (c d:Fin D.components) (y:PositiveLengths s) (f q:ℝ→ℝ) (T S B C:ℝ)
    (hf:HuangTest f T B) (hq:HuangTest q S C):
    (edgePullback D e).volumeProduct G (y.val∘e)*
      rootAverage M (edgePullback D e) (edgePullback_stable D e st) c (positiveLengthEquiv e y) f T*
      rootAverage M (edgePullback D e) (edgePullback_stable D e st) d (positiveLengthEquiv e y) q S=
      D.volumeProduct G y.val*rootAverage M D st c y f T*rootAverage M D st d y q S:=by
  have h0:=edgePullback_root_weight W0 Slices M N D e st c y f T B hf
  have h1:=edgePullback_root_weight W0 Slices M N D e st d y q S C hq
  have hV:=edgePullback_volume_product G D e st y.val (fun i=>(y.property i).le)
  calc
    _=(D.volumeProduct G y.val*rootAverage M D st c y f T)*
        rootAverage M (edgePullback D e) (edgePullback_stable D e st) d (positiveLengthEquiv e y) q S:=by rw [h0]
    _=((edgePullback D e).volumeProduct G (y.val∘e)*
        rootAverage M (edgePullback D e) (edgePullback_stable D e st) d (positiveLengthEquiv e y) q S)*
        rootAverage M D st c y f T:=by rw [hV];ring
    _=(D.volumeProduct G y.val*rootAverage M D st d y q S)*rootAverage M D st c y f T:=by rw [h1]
    _=_:=by ring

end WP.V5.AHJointKernel
