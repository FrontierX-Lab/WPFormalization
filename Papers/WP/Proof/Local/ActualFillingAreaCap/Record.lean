import Papers.WP.Proof.Local.ActualFillingAreaCap.Area
import Papers.WP.Proof.Local.BoundedCarrierCodes.StarRecords

/-! Actual area/negative-Euler support cap for every true root piece,
including k=0. It is obtained geometrically, not by extending the old
k>=1 averaged intrinsic-fibre leaf. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.FillingAreaCap
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} Psi}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
  (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface)) {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
  (q:StarRecord B hc l beta)

include W0 h in
/-- SAME actual record root area is <=4 times its true primitive length. -/
theorem record_fullFilling_area_toReal_le
    (alpha:(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.Primitive)
    (hFill:FullFilling (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model
      (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).boundary alpha) :
    ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.surface.area univ).toReal≤
      4*(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha :=by
  let kappa:=nativeEdges B hc l q.catalogue
  let hS:=nativeEdges_simple B hc l q.catalogue q.simple
  let hD:=nativeEdges_disjoint B hc l q.catalogue q.disjoint
  let FN:=MarkedCut.orderedCut l.group kappa
  let z:=componentPoint B hc l kappa (nativeEdges_injective B hc l q.catalogue) hS hD beta q.root
  have hz:z∈cutOpen l.group FN:=GlobalFactory.lift_mem l.group FN _
  have hb:=sourcePiece_fullFilling_area_le W0 B hc h l FN
    (MarkedCut.orderedCut_simple l.group kappa hS) (MarkedCut.orderedCut_disjoint l.group kappa hD) z hz alpha hFill
  have hr:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have hnon : 0 ≤ 4 * (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha :=
    mul_nonneg (by norm_num) ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.representative alpha).period_pos.le
  change ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.surface.area univ).toReal ≤
    (ENNReal.ofReal (4 * (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha)).toReal at hr
  simpa only [ENNReal.toReal_ofReal hnon] using hr

include W0 h in
/-- Exact source cap m<=2ell/pi, with m the ACTUAL negative Euler/area,
not an arbitrary numeric tag or an extra support/budget field. -/
theorem record_fullFilling_complexity_le
    (alpha:(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.Primitive)
    (hFill:FullFilling (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model
      (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).boundary alpha) :
    ((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.negativeEuler:ℝ)≤
      2*(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha/Real.pi :=by
  let Q:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
  have hb:=record_fullFilling_area_toReal_le W0 B hc h l beta q alpha hFill
  have hg:(Q.model.surface.area univ).toReal=2*Real.pi*(Q.model.negativeEuler:ℝ):=by
    rw [Q.model.gauss_bonnet,ENNReal.toReal_ofReal (by positivity)]
  rw [hg] at hb
  apply (le_div_iff₀ Real.pi_pos).mpr
  nlinarith

include W0 h in
/-- Genuine all-nu orbital vanishing beyond the actual component area cap.
No HuangTest smoothness/positivity or new desired vanishing premise. -/
theorem record_orbital_zero_of_large_area (f:ℝ→ℝ) (T:ℝ)
    (hLarge:4*T<((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.surface.area univ).toReal) :
    (let Q:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      ∑alpha∈(Q.model.curves.short T).filter (FullFilling Q.model Q.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/Q.model.curves.length alpha⌋₊,
          Q.model.curves.length alpha*f ((nu:ℝ)*Q.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*Q.model.curves.length alpha/2))=0 :=by
  dsimp only
  apply Finset.sum_eq_zero
  intro alpha ha
  have hb:=record_fullFilling_area_toReal_le W0 B hc h l beta q alpha (Finset.mem_filter.mp ha).2
  have hl:=((recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.mem_short T alpha).mp
    (Finset.mem_filter.mp ha).1
  change (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.length alpha ≤ T at hl
  exact (by linarith:False).elim

end WP.V5.FillingAreaCap
