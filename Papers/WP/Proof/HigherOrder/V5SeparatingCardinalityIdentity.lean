import Papers.WP.Proof.HigherOrder.V5SeparatingLinearGeometry
import Papers.WP.Proof.HigherOrder.SeparatingRemainderStep

/-! Actual HasSum/cardinality identification in the linear genus region. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma recursiveSeparatingWeightedLow_error_eq_card_of_genus (P:PsiTheory)(g t L:ℕ)(d:List ℕ)
    (hL:1 ≤ L)(Y:ℝ)(hY:Y∈Icc (0:ℝ) y₀)(hg:L+1<g) :
    recursiveSeparatingWeightedLow P g t L d Y-
      truncationValue (separatingSeries P Y (formalHierarchyJet P Y) (L-1) t d) L (1/(complexity g (d.length+1):ℝ))=
      separatingLowRemainder P g t L d Y := by
  rw[recursiveSeparatingWeightedLow_remainder_identity_of_genus P g t L d hL hg Y _ hY]
  unfold separatingLowRemainder
  apply Finset.sum_congr rfl
  intro j hj
  rw[ComplexCanonical.sum_powerset_by_card_truncated (Finset.range d.length) d.length _ (by
    intro I hI hcard
    have hh:=Finset.card_le_card (Finset.mem_powerset.mp hI)
    simp only[Finset.card_range] at hh
    omega)]
  apply Finset.sum_congr rfl
  intro s hsRange
  by_cases hguard:Stable j (s+1) ∧ 2 ≤ 2*j+s ∧ 2*j+s<L
  · rw[ite_eq_left hguard]
    have hs':s<d.length+1:=Finset.mem_range.mp hsRange
    have hv:=low_loss_split_child_valid_of_genus g (d.length+1) j s L hg (by omega) hs'
    have hguard':Stable j (s+1) ∧ 2 ≤ 2*j+s ∧ 2*j+s ≤ L-1:=
      ⟨hguard.1,hguard.2.1,by omega⟩
    have hsum:∀I∈Finset.powersetCard s (Finset.range d.length),Summable (fun l:ℕ=>weight Y l*
        (separatingAtomValue P g t d Y j I l-truncationValue (separatingAtomSeries P Y t d j I l) L (1/(complexity g (d.length+1):ℝ)))):=by
      intro I hI
      have hsub:=(Finset.mem_powersetCard.mp hI).1
      have hc:=(Finset.mem_powersetCard.mp hI).2
      exact (separating_atom_remainder_hasSum P g t j L d I hsub hv.1
        (by simpa only[hc] using hguard.1) (by simpa only[hc] using hv.2) Y _ hY).summable
    have hPull:=Summable.tsum_finsetSum hsum
    unfold separatingCardinalityRemainder
    simp_rw[Finset.mul_sum]
    rw[hPull]
    apply Finset.sum_congr rfl
    intro I hI
    have hc:=(Finset.mem_powersetCard.mp hI).2
    simp only[hc,ite_eq_left hguard']
  · rw[ite_eq_right hguard]
    apply Finset.sum_eq_zero
    intro I hI
    have hc:=(Finset.mem_powersetCard.mp hI).2
    have hg':¬(Stable j (s+1) ∧ 2 ≤ 2*j+s ∧ 2*j+s ≤ L-1):=by
      intro h
      apply hguard
      exact ⟨h.1,h.2.1,by omega⟩
    rw[hc,ite_eq_right hg']


#print axioms recursiveSeparatingWeightedLow_error_eq_card_of_genus
end WP.HigherOrder.V5
