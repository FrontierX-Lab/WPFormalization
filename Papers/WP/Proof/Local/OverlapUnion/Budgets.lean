import Papers.WP.Proof.Local.OverlapUnion.Support
import Papers.WP.Proof.Local.JointCarrierTopology.Types
import Papers.WP.Proof.Critical.ActualNonsimpleSupport.Normalization

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane Classical BigOperators ENNReal
universe u v
namespace WP.V5.Stage1.OverlapUnion
open WP.V5.Local WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry
open WP.V5.Stage1.JointTopology

/-- Exact 4 Lambda0 enclosing-carrier bounds and the finite type box are
obtained from the physical graph length and genuine AREA, never from a
perimeter-to-diameter or perimeter-to-Euler assertion. -/
theorem actual_overlap_union_bounded (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))
    (s t : Finset B.curves.Primitive) (Ps : SupportingPieceData B s) (Pt : SupportingPieceData B t)
    (hs : IsPreconnected (carrier B s)) (ht : IsPreconnected (carrier B t))
    (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
    (hOver : ((Ps.piece.point '' intrinsicInterior Ps.piece.model) ∩
      (Pt.piece.point '' intrinsicInterior Pt.piece.model)).Nonempty)
    (Lambda0 : ℝ) (hLs : (∑ γ ∈ s, B.curves.length γ) ≤ Lambda0)
    (hLt : (∑ γ ∈ t, B.curves.length γ) ≤ Lambda0) :
    ∃ Pu : SupportingPieceData B (s ∪ t),
      ((Ps.piece.point '' intrinsicInterior Ps.piece.model) ∪
        (Pt.piece.point '' intrinsicInterior Pt.piece.model)) ⊆
          Pu.piece.point '' intrinsicInterior Pu.piece.model ∧
      IsConnected (Pu.piece.point '' intrinsicInterior Pu.piece.model) ∧
      Pu.piece.model.surface.area univ ≤ ENNReal.ofReal (4*Lambda0) ∧
      boundaryLength Pu.piece.boundary ≤ 4*Lambda0 ∧
      0 < Pu.piece.model.negativeEuler ∧
      carrierType Pu.piece.model ∈ typeBox (4*Lambda0) ∧
      2*Pu.piece.model.genus+Pu.piece.model.cusps+Pu.piece.model.boundaries ≤
        eulerCap (4*Lambda0)+2 := by
  obtain ⟨Pu,hContains,hConn,hArea,hPerim⟩ :=
    actual_overlapping_support_union B hc l s t Ps Pt hs ht hNon hOver
  have hLength : (∑ γ ∈ s ∪ t, B.curves.length γ) ≤ 2*Lambda0 :=
    (union_period_sum_le B s t).trans (by linarith)
  have hA : Pu.piece.model.surface.area univ ≤ ENNReal.ofReal (4*Lambda0) := by
    apply hArea.trans
    calc
      _ = ENNReal.ofReal (2 * ∑ γ ∈ s ∪ t, B.curves.length γ) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  have hP : boundaryLength Pu.piece.boundary ≤ 4*Lambda0 := hPerim.trans (by linarith)
  have hI : (intrinsicInterior Pu.piece.model).Nonempty := by
    obtain ⟨p,hp⟩ := hConn.nonempty
    obtain ⟨q,hq,_⟩ := hp
    exact ⟨q,hq⟩
  have hpos := WP.V5.Stage1.NonsimpleArea.negativeEuler_pos_of_intrinsicInterior_nonempty
    Pu.piece.model hI
  exact ⟨Pu,hContains,hConn,hA,hP,hpos,carrierType_mem_typeBox _ _ hA hpos,
    complexity_le_of_negativeEuler_le _ _ (negativeEuler_le_of_physical_area _ _ hA)⟩

end WP.V5.Stage1.OverlapUnion
