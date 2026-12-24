import Papers.WP.Proof.Local.FullTwoCarrierPhysical.EmptyRanks
import Papers.WP.Proof.Local.CutSlot.BoundaryCounts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.FullPairPhysical
open WP.External WP.Critical WP.V5.Local WP.V5.GenuineChildCut WP.V5.RawFibre WP.V5.SourceUnbox
open WP.V5.Local.CutSlot WP.V5.CutEdgeReindex WP.V5.Stage1.FullJointMatching
open WP.V5.Stage1.FullPairAdmissible WP.V5.Stage1.TwoCarrierExactWP

/-- The genuine no-exterior source has zero weight outside the ORIGINAL
physical edge budget, by both actual root caps and the actual slot count. -/
theorem empty_kernel_zero_of_large_edge_count {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    (F:FibreFamily G){n r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(he:p.blocks=∅)
    (e:Fin r≃Fin (Fintype.card (EmptyPair p)))(h0 h1:ℕ)(cs:Fin n→Fin 2)
    (g M:ℕ)(hr:2*(M+2)<r)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    emptyAdmissiblePositiveKernel F p he h0 h1 cs e g M x R S hR hS j k hj hk f q=0:=by
  by_contra hnz
  let E:=@emptyNominalCut n r k1 k2 p he e h0 h1 cs
  have hcap:∀v:Fin 2,2*E.genus v+E.boundaryCount v≤M+2:=by
    have hg:CutAdmissible (g:=g) E ∧ (∀v:Fin 2,2*E.genus v+E.boundaryCount v≤M+2):=by
      by_contra hh
      dsimp only [E] at hh
      exact hnz (by simp only [emptyAdmissiblePositiveKernel,ite_eq_right hh])
    exact hg.2
  have hb0:=carrier_boundaryCount E (0:Fin 2) (emptyFirstLab p he e h0 h1 cs)
  have hb1:=carrier_boundaryCount E (1:Fin 2) (emptySecondLab p he e h0 h1 cs)
  have hc0:=hcap 0
  have hc1:=hcap 1
  rw [hb0] at hc0
  rw [hb1] at hc1
  have hcount:=empty_slot_count p he
  have hcard:r=p.pairs.card:=by
    simpa only [Fintype.card_fin,EmptyPair,Fintype.card_coe] using Fintype.card_congr e
  omega

end WP.V5.Stage1.FullPairPhysical
