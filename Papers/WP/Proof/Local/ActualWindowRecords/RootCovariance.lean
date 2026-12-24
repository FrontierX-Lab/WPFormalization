import Papers.WP.Proof.Local.ActualWindowRecords.PieceCovariance

/-! Original ordered-cut descriptor root covariance follows from equality
of the SAME full actual piece, not from weak tags or an added result field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.WindowRecords
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WordLines
open WP.V5.Local.SupportConjugation WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CarrierCut
open WP.V5.CutComponentFamily WP.V5.CutSupport WP.V5.CutFullSupport
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (l:SL2Lift (sourceDeck B.surface))
local instance rootDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance rootFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
  (q:StarRecord B hc l beta) {W:ℝ} (s:Window B r W)
  (he:windowCatalogue B s=q.catalogue)
local notation "kp"=>nativeEdges B hc l q.catalogue
local notation "ki"=>nativeEdges_injective B hc l q.catalogue
local notation "ks"=>nativeEdges_simple B hc l q.catalogue q.simple
local notation "kd"=>nativeEdges_disjoint B hc l q.catalogue q.disjoint
local notation "kt"=>nativeTuple B hc l s
local notation "ti"=>nativeTuple_injective B hc l s
local notation "ts"=>nativeTuple_simple B hc l s
local notation "td"=>nativeTuple_disjoint B hc l s

/-- Equality of the entire true intrinsic piece, including its actual
metric projection and complete physical boundary realization. -/
theorem actual_window_piece_over_record :
    piece B hc l beta s (windowRootOverRecord B hc l beta q s he)=
      recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root := by
  have htrans:
      pieceAt B hc l kp ki ks kd beta (geometricComponentIndex B hc l kp ki ks kd beta
        (recordGeometricComponent B hc l beta q))=
      pieceAt B hc l kt ti ts td beta (windowRootOverRecord B hc l beta q s he):=by
    have h1:=pieceAt_at_geometric B hc l kp ki ks kd beta (recordGeometricComponent B hc l beta q)
    have h2:=pieceAt_at_geometric B hc l kt ti ts td beta
      (nativeComponentCast B l _ _ (window_cut_over_record B hc l beta q s he)
        (recordGeometricComponent B hc l beta q))
    exact h1.trans ((geometricPiece_cast B hc l _ _
      (window_cut_over_record B hc l beta q s he) _ _ _ _ _).trans h2.symm)
  have hcroot:geometricComponentIndex B hc l kp ki ks kd beta
      (recordGeometricComponent B hc l beta q)=q.root:=by
    exact (MarkedCut.componentEquiv l.group kp ki ks kd (source_lift_finite_area B.surface hc l) beta).apply_symm_apply q.root
  rw [hcroot] at htrans
  exact htrans.symm

theorem window_source_catalogue :
    Finset.univ.image (sourceCurve B hc l kt)=windowCatalogue B s := by
  congr 1
  funext i
  exact (primitiveEquiv B.surface hc B.curves l).symm_apply_apply (s.val i)

/-- Original Window edge labels remain all incident to the SAME actual
root. The proof retains physical loop germs through the true slot dictionary. -/
theorem actual_window_root_allIncident :
    ∀e:Fin r,∃b:Fin 2,(descriptor B hc l beta s).edgeVertex (e,b)=
      windowRootOverRecord B hc l beta q s he := by
  apply (all_incident_iff_catalogue B hc l kt ti ts td beta _).mpr
  change boundaryCatalogue B (piece B hc l beta s _)=_
  rw [actual_window_piece_over_record,record_catalogue B hc l q.catalogue q.simple q.disjoint beta q.root q.allIncident,
    window_source_catalogue,he]

theorem actual_window_root_genus :
    (descriptor B hc l beta s).genus (windowRootOverRecord B hc l beta q s he)=
      (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta).genus q.root := by
  exact (pieceAt_genus B hc l kt ti ts td beta _).symm.trans
    ((congrArg (fun Q:IntrinsicPiece B=>Q.model.genus)
      (actual_window_piece_over_record B hc l beta q s he)).trans
        (pieceAt_genus B hc l kp ki ks kd beta q.root))

theorem actual_window_root_boundaryCount :
    (descriptor B hc l beta s).boundaryCount (windowRootOverRecord B hc l beta q s he)=
      (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta).boundaryCount q.root := by
  exact (sourceBoundaryCount B hc l kt ti ts td beta _).trans
    ((congrArg (fun Q:IntrinsicPiece B=>Q.model.cusps+Q.model.boundaries)
      (actual_window_piece_over_record B hc l beta q s he)).trans
        (sourceBoundaryCount B hc l kp ki ks kd beta q.root).symm)

theorem actual_window_legitimate_iff (M:ℕ) :
    legitimateRoot (descriptor B hc l beta s) M (windowRootOverRecord B hc l beta q s he) ↔
      legitimateRoot (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta) M q.root := by
  have hbudget:=congrArg₂ (fun a b:ℕ=>2*a+b)
    (actual_window_root_genus B hc l beta q s he)
    (actual_window_root_boundaryCount B hc l beta q s he)
  constructor
  · intro hcap
    exact ⟨q.allIncident,hbudget ▸ hcap.2⟩
  · intro hcap
    exact ⟨actual_window_root_allIncident B hc l beta q s he,hbudget.symm ▸ hcap.2⟩

end WP.V5.WindowRecords
