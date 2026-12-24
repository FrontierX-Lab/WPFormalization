import Papers.WP.Proof.Local.PositiveGenusStarCount.Index
import Papers.WP.Proof.Geometry.OriginalMarkedCut.SourceBudgets
import Papers.WP.Proof.Local.ActualCutComponentFamily.Labels

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Local.PositiveEnvelope
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.PositiveStarCount WP.V5.BoundedCodes
open WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.Critical
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
local instance envelopeLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance envelopeLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (q : StarRecord B hc l beta)

/-- All boundary germs, including both sides of self-paired edges. -/
theorem actual_record_boundary_count_le_twice_edges : ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)).model.boundaries≤2*q.catalogue.card := by
  have h:=Fintype.card_le_of_injective
    (fun j : Fin ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)).model.boundaries=>(halfSideEquiv B hc l (nativeEdges B hc l q.catalogue) (nativeEdges_injective B hc l q.catalogue) (nativeEdges_simple B hc l q.catalogue q.simple) (nativeEdges_disjoint B hc l q.catalogue q.disjoint) beta q.root j).val)
    (fun i j he=>(halfSideEquiv B hc l (nativeEdges B hc l q.catalogue) (nativeEdges_injective B hc l q.catalogue) (nativeEdges_simple B hc l q.catalogue q.simple) (nativeEdges_disjoint B hc l q.catalogue q.disjoint) beta q.root).injective (Subtype.ext he))
  simpa only [Fintype.card_fin,Fintype.card_prod,Nat.mul_comm] using h

/-- EACH literal component boundary period is an original catalogue length. -/
theorem actual_record_boundary_period_le (W : ℝ) (hShort : q.catalogue⊆B.curves.short W)
    (j : Fin ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)).model.boundaries) : sourceBoundaryPeriods B hc l (nativeEdges B hc l q.catalogue) (nativeEdges_injective B hc l q.catalogue) (nativeEdges_simple B hc l q.catalogue q.simple) (nativeEdges_disjoint B hc l q.catalogue q.disjoint) beta q.root j≤W := by
  change ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)).model.curves.length (((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)).boundary.curve j)≤W
  apply (slot_period B hc l (nativeEdges B hc l q.catalogue) (nativeEdges_injective B hc l q.catalogue) (nativeEdges_simple B hc l q.catalogue q.simple) (nativeEdges_disjoint B hc l q.catalogue q.disjoint) beta q.root j).le.trans
  change B.curves.length (sourceCurve B hc l (nativeEdges B hc l q.catalogue) _ )≤W
  rw [sourceCurve_nativeEdges B hc l q.catalogue]
  exact (B.curves.mem_short W _).mp (hShort (q.catalogue.equivFin.symm _).property)

theorem actual_record_perimeter_le (K : ℕ) (W : ℝ) (hW : 0≤W)
    (hr : q.catalogue.card≤K) (hShort : q.catalogue⊆B.curves.short W) :
    (∑j : Fin ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)).model.boundaries,sourceBoundaryPeriods B hc l (nativeEdges B hc l q.catalogue) (nativeEdges_injective B hc l q.catalogue) (nativeEdges_simple B hc l q.catalogue q.simple) (nativeEdges_disjoint B hc l q.catalogue q.disjoint) beta q.root j)≤2*K*W := by
  calc
    _≤∑_j : Fin ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)).model.boundaries,W:=Finset.sum_le_sum (fun j _=>
      actual_record_boundary_period_le B hc l beta q W hShort j)
    _=(((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)).model.boundaries:ℝ)*W:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _≤2*K*W:=by
      have hb : ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)).model.boundaries≤2*K:=
        (actual_record_boundary_count_le_twice_edges B hc l beta q).trans (Nat.mul_le_mul_left 2 hr)
      have hbR : (((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)).model.boundaries:ℝ)≤2*K:=by exact_mod_cast hb
      exact mul_le_mul_of_nonneg_right hbR hW

/-- Native and original-source universe lift have EXACTLY the same measure. -/
theorem actual_record_native_area_eq_source :
    (recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root).area univ=
      ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)).model.surface.area univ := by
  let P0:=MarkedCut.pieceAt l.group (nativeEdges B hc l q.catalogue) (nativeEdges_injective B hc l q.catalogue) (nativeEdges_simple B hc l q.catalogue q.simple) (nativeEdges_disjoint B hc l q.catalogue q.disjoint) (source_lift_finite_area B.surface hc l) beta q.root
  have he:=WP.V5.Stage1.IntrinsicULift.sourcePiece_model_area_image B hc l P0 univ
  have hu : ULift.up '' (univ : Set P0.model.surface.Point)=univ:=
    Set.image_univ_of_surjective ULift.up_surjective
  rw [hu] at he
  exact he.symm

/-- A true area bound from Gauss--Bonnet and actual finite type; no perimeter
bound is used to infer area. The harmless larger polynomial avoids subtraction. -/
theorem actual_record_native_area_le (K M : ℕ)
    (hr : q.catalogue.card≤K) (hh : ((starDescriptor B hc l beta q)).genus q.root≤M) (ha : CutGraphData.cuspCount (starDescriptor B hc l beta q) q.root≤M) :
    (recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root).area univ≤
      ENNReal.ofReal (2*Real.pi*(3*M+2*K)) := by
  rw [actual_record_native_area_eq_source B hc l beta q,((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)).model.gauss_bonnet]
  apply ENNReal.ofReal_le_ofReal
  have he:=((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)).model.euler_eq
  have hg:=pieceAt_genus B hc l (nativeEdges B hc l q.catalogue) (nativeEdges_injective B hc l q.catalogue) (nativeEdges_simple B hc l q.catalogue q.simple) (nativeEdges_disjoint B hc l q.catalogue q.disjoint) beta q.root
  have hcu:=pieceAt_cusps B hc l (nativeEdges B hc l q.catalogue) (nativeEdges_injective B hc l q.catalogue) (nativeEdges_simple B hc l q.catalogue q.simple) (nativeEdges_disjoint B hc l q.catalogue q.disjoint) beta q.root
  have hb : ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)).model.boundaries≤2*K:=
    (actual_record_boundary_count_le_twice_edges B hc l beta q).trans (Nat.mul_le_mul_left 2 hr)
  have hm : ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)).model.negativeEuler≤3*M+2*K := by
    change ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)).model.genus=((starDescriptor B hc l beta q)).genus q.root at hg
    change ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)).model.cusps=CutGraphData.cuspCount (starDescriptor B hc l beta q) q.root at hcu
    rw [hg,hcu] at he
    omega
  have hmR : (((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)).model.negativeEuler:ℝ)≤3*M+2*K:=by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_left hmR (by positivity)

end WP.V5.Local.PositiveEnvelope
