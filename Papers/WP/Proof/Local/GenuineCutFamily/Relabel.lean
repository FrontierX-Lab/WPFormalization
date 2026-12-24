import Papers.WP.Proof.Local.ActualCutComponentFamily.Labels
import Papers.WP.Proof.Local.GenuineCutModuli.DisintegrationTarget

/-! Entire physical component-slot relabelling through ONE genuine cut
isomorphism. Original cusp labels and BOTH signed half-sides are retained;
no arbitrary action or measure map on G.Moduli is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.ReindexedCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (l:SL2Lift (sourceDeck B.surface))
local instance relabelLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance relabelLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {k n:ℕ} (κ:Fin k→Classes.Primitive l.group) (hi:Function.Injective κ)
  (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (beta:Fin n≃ParabolicCuspClass l.group)
local notation "D"=>cutData B hc l κ hi hs hd beta
variable (E:MulticurveCutData n k) (a:MulticurveCutData.Isomorphism (cutData B hc l κ hi hs hd beta) E)
  (c:Fin (cutData B hc l κ hi hs hd beta).components)

def componentSlots :
    Fin ((pieceAt B hc l κ hi hs hd beta c).model.cusps+
      (pieceAt B hc l κ hi hs hd beta c).model.boundaries)≃Fin (E.boundaryCount (a.vertexEquiv c)):=
  (sourceSlotEquiv B hc l κ hi hs hd beta c).trans (a.boundaryIndexEquiv c)

theorem componentSlots_lengths :
    E.boundaryLengths (sourceEdgeLengths B hc l κ) (a.vertexEquiv c) ∘
      componentSlots B hc l κ hi hs hd beta E a c=
      WP.V5.Spectral.carrierBoundaryLengths (pieceAt B hc l κ hi hs hd beta c).model.cusps
        (sourceBoundaryPeriods B hc l κ hi hs hd beta c):=by
  funext i
  have h1:=congrFun (a.boundaryLengths_reindex (sourceEdgeLengths B hc l κ) c)
    (sourceSlotEquiv B hc l κ hi hs hd beta c i)
  exact h1.trans (congrFun (sourceSlotEquiv_lengths B hc l κ hi hs hd beta c) i)

theorem boundaryMap_eq (b:(D).Boundary c) :
    WP.V5.GenuineChildCut.boundaryMap (D) a c b=a.boundaryEquiv c b:=by
  cases b <;> rfl

/-- Both signed sides survive the actual target label transport. -/
theorem componentSlots_halfside (j:Fin (pieceAt B hc l κ hi hs hd beta c).model.boundaries) :
    componentSlots B hc l κ hi hs hd beta E a c
      (Fin.natAdd (pieceAt B hc l κ hi hs hd beta c).model.cusps j)=
      Fintype.equivFin (E.Boundary (a.vertexEquiv c))
        (WP.V5.GenuineChildCut.boundaryMap (D) a c
          (Sum.inr (halfSideEquiv B hc l κ hi hs hd beta c j))):=by
  unfold componentSlots
  rw [Equiv.trans_apply,WP.V5.CutComponentFamily.component_slot_label B hc l κ hi hs hd beta c j,
    boundaryMap_eq]
  simp only [MulticurveCutData.Isomorphism.boundaryIndexEquiv,Equiv.trans_apply]
  exact congrArg (fun b:(D).Boundary c=>Fintype.equivFin (E.Boundary (a.vertexEquiv c)) (a.boundaryEquiv c b))
    ((@Fintype.equivFin ((D).Boundary c) (MulticurveCutData.instFintypeBoundary (D) c)).symm_apply_apply (Sum.inr (halfSideEquiv B hc l κ hi hs hd beta c j)))

theorem componentSlots_cusp (j:Fin (pieceAt B hc l κ hi hs hd beta c).model.cusps) :
    componentSlots B hc l κ hi hs hd beta E a c
      (Fin.castAdd (pieceAt B hc l κ hi hs hd beta c).model.boundaries j)=
      Fintype.equivFin (E.Boundary (a.vertexEquiv c))
        (WP.V5.GenuineChildCut.boundaryMap (D) a c
          (Sum.inl (cuspEquiv B hc l κ hi hs hd beta c j))):=by
  unfold componentSlots
  rw [Equiv.trans_apply,WP.V5.CutComponentFamily.component_cusp_slot B hc l κ hi hs hd beta c j,
    boundaryMap_eq]
  simp only [MulticurveCutData.Isomorphism.boundaryIndexEquiv,Equiv.trans_apply]
  exact congrArg (fun b:(D).Boundary c=>Fintype.equivFin (E.Boundary (a.vertexEquiv c)) (a.boundaryEquiv c b))
    ((@Fintype.equivFin ((D).Boundary c) (MulticurveCutData.instFintypeBoundary (D) c)).symm_apply_apply (Sum.inl (cuspEquiv B hc l κ hi hs hd beta c j)))
end WP.V5.ReindexedCut
