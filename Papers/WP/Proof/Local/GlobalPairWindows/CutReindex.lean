import Papers.WP.Proof.Local.GlobalPairWindows.EdgeCover

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.GlobalPairWindows
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CutSupport WP.V5.WindowRecords WP.V5.CutComponentFamily WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r m : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (kappa : Fin r→Classes.Primitive l.group) (hi : Function.Injective kappa)
  (hs : ∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
  (tau : Fin m→Classes.Primitive l.group) (ti : Function.Injective tau)
  (ts : ∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (tau i)).axis)
    (Ico 0 (Classes.length l.group (tau i))))
  (td : ∀i j,i≠j→Disjoint (Classes.trace l.group (tau i)) (Classes.trace l.group (tau j)))
  (he : MarkedCut.orderedCut l.group kappa=MarkedCut.orderedCut l.group tau)

/-- The actual root-index equivalence for TWO enumerations of the SAME
geometric cut. It uses the existing unique component transport; no root
selector, partial-core global cover or same-image isometry is invented. -/
def rootEquiv : Fin (cutData B hc l kappa hi hs hd beta).components≃
    Fin (cutData B hc l tau ti ts td beta).components:=
  (MarkedCut.componentEquiv l.group kappa hi hs hd (source_lift_finite_area B.surface hc l) beta).symm.trans
    ((nativeComponentCast B l _ _ he).trans
      (MarkedCut.componentEquiv l.group tau ti ts td (source_lift_finite_area B.surface hc l) beta))

/-- Entire intrinsic pieces agree under actual cut-set/root transport. -/
theorem pieceAt_rootEquiv (c : Fin (cutData B hc l kappa hi hs hd beta).components) :
    pieceAt B hc l kappa hi hs hd beta c=
      pieceAt B hc l tau ti ts td beta (rootEquiv B hc l beta kappa hi hs hd tau ti ts td he c):=by
  let v:=(MarkedCut.componentEquiv l.group kappa hi hs hd (source_lift_finite_area B.surface hc l) beta).symm c
  have hv : geometricComponentIndex B hc l kappa hi hs hd beta v=c:=Equiv.apply_symm_apply _ _
  have hh:=(pieceAt_at_geometric B hc l kappa hi hs hd beta v).trans
    ((geometricPiece_cast B hc l _ _ he
      (MarkedCut.orderedCut_simple l.group kappa hs) (MarkedCut.orderedCut_disjoint l.group kappa hd)
      (MarkedCut.orderedCut_simple l.group tau ts) (MarkedCut.orderedCut_disjoint l.group tau td) v).trans
        (pieceAt_at_geometric B hc l tau ti ts td beta (nativeComponentCast B l _ _ he v)).symm)
  rw [hv] at hh
  exact hh

/-- Actual complete component groups and their full support events agree. -/
theorem actual_group_rootEquiv (h : DeckRegularity B.surface)
    (c : Fin (cutData B hc l kappa hi hs hd beta).components) :
    actualComponentCoreGroup B hc h l kappa hi hs hd beta c=
      actualComponentCoreGroup B hc h l tau ti ts td beta
        (rootEquiv B hc l beta kappa hi hs hd tau ti ts td he c):=by
  let v:=(MarkedCut.componentEquiv l.group kappa hi hs hd (source_lift_finite_area B.surface hc l) beta).symm c
  have hv : geometricComponentIndex B hc l kappa hi hs hd beta v=c:=Equiv.apply_symm_apply _ _
  have hh:=actual_component_group_reindex B hc h l kappa hi hs hd beta tau ti ts td he v
  rw [hv] at hh
  exact hh

/-- Genus equality comes from the entire true piece equality. -/
theorem genus_rootEquiv (c : Fin (cutData B hc l kappa hi hs hd beta).components) :
    (cutData B hc l tau ti ts td beta).genus (rootEquiv B hc l beta kappa hi hs hd tau ti ts td he c)=
      (cutData B hc l kappa hi hs hd beta).genus c:=by
  exact (pieceAt_genus B hc l tau ti ts td beta _).symm.trans
    ((congrArg (fun Q : IntrinsicPiece B=>Q.model.genus)
      (pieceAt_rootEquiv B hc l beta kappa hi hs hd tau ti ts td he c).symm).trans
        (pieceAt_genus B hc l kappa hi hs hd beta c))

/-- ALL inherited cusp and formal boundary slots are retained. -/
theorem boundaryCount_rootEquiv (c : Fin (cutData B hc l kappa hi hs hd beta).components) :
    (cutData B hc l tau ti ts td beta).boundaryCount (rootEquiv B hc l beta kappa hi hs hd tau ti ts td he c)=
      (cutData B hc l kappa hi hs hd beta).boundaryCount c:=by
  exact (sourceBoundaryCount B hc l tau ti ts td beta _).trans
    ((congrArg (fun Q : IntrinsicPiece B=>Q.model.cusps+Q.model.boundaries)
      (pieceAt_rootEquiv B hc l beta kappa hi hs hd tau ti ts td he c).symm).trans
        (sourceBoundaryCount B hc l kappa hi hs hd beta c).symm)

include he in
/-- SAME true geometric cut has the SAME original physical curve set. -/
theorem source_catalogue_eq_of_orderedCut_eq :
    Finset.univ.image (sourceCurve B hc l kappa)=Finset.univ.image (sourceCurve B hc l tau):=by
  have hk : Finset.univ.image (sourceCurve B hc l kappa)=
      (MarkedCut.orderedCut l.group kappa).image (primitiveEquiv B.surface hc B.curves l).symm:=by
    rw [MarkedCut.orderedCut,Finset.image_image]
    rfl
  have ht : Finset.univ.image (sourceCurve B hc l tau)=
      (MarkedCut.orderedCut l.group tau).image (primitiveEquiv B.surface hc B.curves l).symm:=by
    rw [MarkedCut.orderedCut,Finset.image_image]
    rfl
  rw [hk,ht,he]

end WP.V5.Stage1.GlobalPairWindows
