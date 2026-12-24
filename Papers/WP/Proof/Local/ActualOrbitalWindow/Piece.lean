import Papers.WP.Proof.Local.ActualWindowRecords.PieceCovariance
import Papers.WP.Proof.Local.ActualWindowRecords.Factorial
import Papers.WP.Proof.Local.ActualFillingCarrierRecord.Source

/-! SAME true actual piece, before all functions, under original edge
ordering. The new consumer is FullFilling AH, never a renamed tuple fibre. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.OrbitalWindow
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.WindowRecords
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface))
local instance windowDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance windowFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
  (q:StarRecord B hc l beta) {W:ℝ} (s:Window B r W)
  (he:windowCatalogue B s=q.catalogue)
/-- Equality of the FULL actual intrinsic piece under two enumerations of
one cut catalogue and the SAME actual complement component. All boundary
slots, both loop germs, metric/area/primitive catalogue remain literal data. -/
theorem recordPiece_eq_windowPiece :
    recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root=
      piece B hc l beta s (windowRootOverRecord B hc l beta q s he) :=by
  let kp:=nativeEdges B hc l q.catalogue
  let ki:=nativeEdges_injective B hc l q.catalogue
  let ks:=nativeEdges_simple B hc l q.catalogue q.simple
  let kd:=nativeEdges_disjoint B hc l q.catalogue q.disjoint
  let kt:=nativeTuple B hc l s
  let ti:=nativeTuple_injective B hc l s
  let ts:=nativeTuple_simple B hc l s
  let td:=nativeTuple_disjoint B hc l s
  let v:=recordGeometricComponent B hc l beta q
  let hcut:=window_cut_over_record B hc l beta q s he
  have hr:geometricComponentIndex B hc l kp ki ks kd beta v=q.root:=
    (MarkedCut.componentEquiv l.group kp ki ks kd (source_lift_finite_area B.surface hc l) beta).apply_symm_apply q.root
  have hp:recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root=
      geometricPiece B hc l _ (MarkedCut.orderedCut_simple l.group kp ks)
        (MarkedCut.orderedCut_disjoint l.group kp kd) v:=by
    change pieceAt B hc l kp ki ks kd beta q.root=_
    rw [←hr]
    exact pieceAt_at_geometric B hc l kp ki ks kd beta v
  have hcast:=geometricPiece_cast B hc l _ _ hcut
    (MarkedCut.orderedCut_simple l.group kp ks) (MarkedCut.orderedCut_disjoint l.group kp kd)
    (MarkedCut.orderedCut_simple l.group kt ts) (MarkedCut.orderedCut_disjoint l.group kt td) v
  have hw:=pieceAt_at_geometric B hc l kt ti ts td beta (nativeComponentCast B l _ _ hcut v)
  exact hp.trans (hcast.trans hw.symm)

/-- Exact ALL-positive-repetition physical AH covariance; no isometry or
filling-preservation result is assumed. It follows from whole actual data equality. -/
theorem actual_window_orbital_over_record (f:ℝ→ℝ) (T:ℝ) :
    (let P:=piece B hc l beta s (windowRootOverRecord B hc l beta q s he)
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2))=
    (let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2)) :=by
  exact congrArg (fun P:IntrinsicPiece B=>
    ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
      ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
        P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
          Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2))
    (recordPiece_eq_windowPiece B hc l beta q s he).symm

end WP.V5.OrbitalWindow
