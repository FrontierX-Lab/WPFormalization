import Papers.WP.Proof.Local.ActualWindowRecords.PieceCovariance

/-! Root reindexing is actual finite-cut component transport. All
geometric objects and incidence conditions are preserved internally. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.RootedWindows
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.WindowRecords WP.V5.CarrierCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (l:SL2Lift (sourceDeck B.surface))
local instance transportDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance transportFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
local notation "HF"=>source_lift_finite_area B.surface hc l
variable {k m n:ℕ}
  (kp:Fin k→Classes.Primitive l.group) (ki:Function.Injective kp)
  (ks:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kp i)).axis)
    (Ico 0 (Classes.length l.group (kp i))))
  (kd:∀i j,i≠j→Disjoint (Classes.trace l.group (kp i)) (Classes.trace l.group (kp j)))
  (tp:Fin m→Classes.Primitive l.group) (ti:Function.Injective tp)
  (ts:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (tp i)).axis)
    (Ico 0 (Classes.length l.group (tp i))))
  (td:∀i j,i≠j→Disjoint (Classes.trace l.group (tp i)) (Classes.trace l.group (tp j)))
  (beta:Fin n≃ParabolicCuspClass l.group)
  (he:MarkedCut.orderedCut l.group kp=MarkedCut.orderedCut l.group tp)

/-- The finite root indices are only coordinates of actual components. -/
def rootEquiv : Fin (cutData B hc l kp ki ks kd beta).components≃
    Fin (cutData B hc l tp ti ts td beta).components :=
  (MarkedCut.componentEquiv l.group kp ki ks kd HF beta).symm.trans
    ((nativeComponentCast B l _ _ he).trans (MarkedCut.componentEquiv l.group tp ti ts td HF beta))

theorem nativeComponentCast_symm (F K:Finset (Classes.Primitive l.group)) (hF:F=K) :
    nativeComponentCast B l K F hF.symm=(nativeComponentCast B l F K hF).symm := by
  subst K
  rfl

theorem rootEquiv_symm :
    rootEquiv B hc l tp ti ts td kp ki ks kd beta he.symm=
      (rootEquiv B hc l kp ki ks kd tp ti ts td beta he).symm := by
  unfold rootEquiv
  rw [nativeComponentCast_symm B l _ _ he]
  rfl

/-- The SAME whole actual metric/boundary piece follows this transport. -/
theorem piece_rootEquiv (c:Fin (cutData B hc l kp ki ks kd beta).components) :
    pieceAt B hc l kp ki ks kd beta c=
      pieceAt B hc l tp ti ts td beta (rootEquiv B hc l kp ki ks kd tp ti ts td beta he c) := by
  let a:=MarkedCut.componentEquiv l.group kp ki ks kd HF beta
  let v:=a.symm c
  have h1:=pieceAt_at_geometric B hc l kp ki ks kd beta v
  have h2:=pieceAt_at_geometric B hc l tp ti ts td beta (nativeComponentCast B l _ _ he v)
  have hpiece:=h1.trans ((geometricPiece_cast B hc l _ _ he _ _ _ _ v).trans h2.symm)
  have hroot:geometricComponentIndex B hc l kp ki ks kd beta v=c:=a.apply_symm_apply c
  rw [hroot] at hpiece
  exact hpiece

include he in
theorem physical_source_catalogue_eq :
    Finset.univ.image (sourceCurve B hc l kp)=Finset.univ.image (sourceCurve B hc l tp) := by
  have hcat (r:ℕ) (p:Fin r→Classes.Primitive l.group) :
      Finset.univ.image (sourceCurve B hc l p)=
        (MarkedCut.orderedCut l.group p).image (primitiveEquiv B.surface hc B.curves l).symm := by
    unfold MarkedCut.orderedCut
    rw [Finset.image_image]
    rfl
  rw [hcat,hcat,he]

theorem all_incident_rootEquiv (c:Fin (cutData B hc l kp ki ks kd beta).components) :
    (∀e:Fin k,∃b:Fin 2,(cutData B hc l kp ki ks kd beta).edgeVertex (e,b)=c) ↔
      (∀e:Fin m,∃b:Fin 2,(cutData B hc l tp ti ts td beta).edgeVertex (e,b)=
        rootEquiv B hc l kp ki ks kd tp ti ts td beta he c) := by
  have hpiece:=congrArg (boundaryCatalogue B) (piece_rootEquiv B hc l kp ki ks kd tp ti ts td beta he c)
  have hcat:=physical_source_catalogue_eq B hc l kp tp he
  constructor
  · intro hs
    apply (all_incident_iff_catalogue B hc l tp ti ts td beta _).mpr
    exact hpiece.symm.trans (((all_incident_iff_catalogue B hc l kp ki ks kd beta c).mp hs).trans hcat)
  · intro hs
    apply (all_incident_iff_catalogue B hc l kp ki ks kd beta _).mpr
    exact hpiece.trans (((all_incident_iff_catalogue B hc l tp ti ts td beta _).mp hs).trans hcat.symm)

end WP.V5.RootedWindows
