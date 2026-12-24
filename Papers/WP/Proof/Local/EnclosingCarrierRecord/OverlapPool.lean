import Papers.WP.Proof.Local.EnclosingCarrierRecord.PhysicalCarrier
import Papers.WP.Proof.Local.OverlapUnion.Budgets

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Stage1.EnclosingRecord
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.V5.Local.Joint WP.V5.Local.SupportConjugation
open WP.V5.Stage1.BoundedCarrierCount WP.V5.Stage1.JointTopology
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : WP.V5.Local.SL2Lift (sourceDeck B.surface))
  (SP : SupportingPieceClassics B hc)
include l

/-- The TRUE common union support of overlapping original nonannular
carriers enters the SAME counted physical-carrier pool. Exact 4 Lambda
area/perimeter and all source topology clauses come from the actual union
producer, not an extra budget or classification field. -/
theorem actual_overlapping_supports_enter_counted_pool
    (s t : Finset B.curves.Primitive) (Ps : SupportingPieceData B s) (Pt : SupportingPieceData B t)
    (hs : IsPreconnected (carrier B s)) (ht : IsPreconnected (carrier B t))
    (hNon : 2 ≤ s.card ∨ ∃g∈s,¬SimpleTrace B g)
    (hOver : ((Ps.piece.point '' intrinsicInterior Ps.piece.model)∩
      (Pt.piece.point '' intrinsicInterior Pt.piece.model)).Nonempty)
    (Lambda : ℝ) (hLs : (∑g∈s,B.curves.length g)≤Lambda)
    (hLt : (∑g∈t,B.curves.length g)≤Lambda) :
    ∃Y : PhysicalBoundedCarrier B hc SP (4*Lambda) (4*Lambda),
      ((Ps.piece.point '' intrinsicInterior Ps.piece.model)∪
        (Pt.piece.point '' intrinsicInterior Pt.piece.model))⊆Y.val.val ∧
      ∃Pu : SupportingPieceData B (s∪t),
        Y.val.val=Pu.piece.point '' intrinsicInterior Pu.piece.model ∧
        IsConnected Y.val.val ∧ 0<Pu.piece.model.negativeEuler ∧
        carrierType Pu.piece.model∈typeBox (4*Lambda) ∧
        2*Pu.piece.model.genus+Pu.piece.model.cusps+Pu.piece.model.boundaries≤eulerCap (4*Lambda)+2 :=by
  obtain ⟨Pu,hContains,hConn,hA,hP,hPos,hType,hComplex⟩:=
    WP.V5.Stage1.OverlapUnion.actual_overlap_union_bounded B hc l s t Ps Pt hs ht hNon hOver Lambda hLs hLt
  have hconn:=WP.V5.Stage1.OverlapUnion.overlapping_carrier_union_preconnected B hc s t Ps Pt hs ht hOver
  have hsne : s.Nonempty:=by
    rcases hNon with h|⟨g,hg,_⟩
    · exact Finset.card_pos.mp (by omega)
    · exact ⟨g,hg⟩
  have hU : (s∪t).Nonempty:=hsne.mono Finset.subset_union_left
  have hNu : 2 ≤ (s∪t).card ∨ ∃g∈s∪t,¬SimpleTrace B g:=by
    rcases hNon with h|⟨g,hg,hn⟩
    · exact Or.inl (h.trans (Finset.card_le_card Finset.subset_union_left))
    · exact Or.inr ⟨g,Finset.mem_union_left t hg,hn⟩
  obtain ⟨Y,hY⟩:=actual_support_has_bounded_carrier_record B hc SP (s∪t) hU hconn hNu Pu
    (4*Lambda) (4*Lambda) hA hP
  refine ⟨Y,?_,Pu,hY,?_,hPos,hType,hComplex⟩
  · rw [hY];exact hContains
  · rw [hY];exact hConn

end WP.V5.Stage1.EnclosingRecord
