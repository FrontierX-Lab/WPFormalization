import Papers.WP.Proof.Local.GlobalPairWindows.CutReindex
import Papers.WP.Proof.Local.PairCutCover.Data

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.GlobalPairWindows
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CutSupport WP.V5.WindowRecords
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

private theorem indexCover_iff_or {n r : ℕ} (D : MulticurveCutData n r)
    (roots : Fin 2→Fin D.components) :
    (∀e : Fin r,∃b : Fin 2,∃i : Fin 2,D.edgeVertex (e,b)=roots i) ↔
      (∀e : Fin r,∃b : Fin 2,D.edgeVertex (e,b)=roots 0 ∨ D.edgeVertex (e,b)=roots 1):=by
  constructor
  · intro h e
    obtain ⟨b,i,hi⟩:=h e
    fin_cases i
    · exact ⟨b,Or.inl hi⟩
    · exact ⟨b,Or.inr hi⟩
  · intro h e
    obtain ⟨b,hb|hb⟩:=h e
    · exact ⟨b,0,hb⟩
    · exact ⟨b,1,hb⟩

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

/-- Genuine two-root edge cover is unchanged by the actual enumeration
transport, proved through the entire physical boundary catalogue. -/
theorem pair_edge_cover_rootEquiv
    (c d : Fin (cutData B hc l kappa hi hs hd beta).components) :
    (∀e : Fin r,∃b : Fin 2,(cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=c ∨
      (cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=d) ↔
    (∀e : Fin m,∃b : Fin 2,(cutData B hc l tau ti ts td beta).edgeVertex (e,b)=
        rootEquiv B hc l beta kappa hi hs hd tau ti ts td he c ∨
      (cutData B hc l tau ti ts td beta).edgeVertex (e,b)=
        rootEquiv B hc l beta kappa hi hs hd tau ti ts td he d):=by
  rw [pair_edge_cover_iff_catalogue B hc l beta kappa hi hs hd c d,
    pair_edge_cover_iff_catalogue B hc l beta tau ti ts td _ _,
    pieceAt_rootEquiv B hc l beta kappa hi hs hd tau ti ts td he c,
    pieceAt_rootEquiv B hc l beta kappa hi hs hd tau ti ts td he d,
    source_catalogue_eq_of_orderedCut_eq B hc l kappa tau he]

/-- ALL original pair eligibility data transport: order/distinctness,
individual actual root caps and every original edge incidence. -/
theorem pair_eligible_rootEquiv (M : ℕ)
    (roots : Fin 2→Fin (cutData B hc l kappa hi hs hd beta).components) :
    PairCutCover.Eligible (cutData B hc l kappa hi hs hd beta) M roots ↔
      PairCutCover.Eligible (cutData B hc l tau ti ts td beta) M
        (fun i=>rootEquiv B hc l beta kappa hi hs hd tau ti ts td he (roots i)):=by
  let e:=rootEquiv B hc l beta kappa hi hs hd tau ti ts td he
  constructor
  · intro hh
    refine ⟨e.injective.comp hh.1,?_,?_⟩
    · intro i
      rw [genus_rootEquiv,boundaryCount_rootEquiv]
      exact hh.2.1 i
    · exact (indexCover_iff_or _ _).mpr
        ((pair_edge_cover_rootEquiv B hc l beta kappa hi hs hd tau ti ts td he (roots 0) (roots 1)).mp
          ((indexCover_iff_or _ _).mp hh.2.2))
  · intro hh
    refine ⟨?_,?_,?_⟩
    · intro i j hij
      exact hh.1 (congrArg e hij)
    · intro i
      have hb:=hh.2.1 i
      rw [genus_rootEquiv,boundaryCount_rootEquiv] at hb
      exact hb
    · exact (indexCover_iff_or _ _).mpr
        ((pair_edge_cover_rootEquiv B hc l beta kappa hi hs hd tau ti ts td he (roots 0) (roots 1)).mpr
          ((indexCover_iff_or _ _).mp hh.2.2))

end WP.V5.Stage1.GlobalPairWindows
