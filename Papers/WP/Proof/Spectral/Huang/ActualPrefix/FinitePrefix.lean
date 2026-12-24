import Papers.WP.Proof.Spectral.Huang.ActualPrefix.MultiplierMajorant
import Papers.WP.Proof.Spectral.Huang.Mean.FiniteSpectralSums

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.ActualPrefix
open Set MeasureTheory WP.External CriticalMeanProof
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:HuangCarrierGeometry G H}
  (S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)

lemma exceptionalTerm_nonneg (b:HuangBump){g n:ℕ}(X:G.Moduli g n (fun _=>0))
    (ψ:ℝ→ℝ)(hψ:∀x,0 ≤ ψ x)(j:ℕ) : 0 ≤ exceptionalTerm S b X ψ j := by
  delta exceptionalTerm
  cases he:S.positiveEigenvalue X j with
  | none=>change (0:ℝ) ≤ 0;exact le_rfl
  | some ell=>
      change 0 ≤ if 0 < ell ∧ ell < 1/4 then ψ (exceptionalMultiplier b ell) else 0
      by_cases h:0 < ell ∧ ell < 1/4
      · rw [ite_eq_left h]
        exact hψ _
      · rw [ite_eq_right h]

include RH

/-- The actual finite RH prefix, including every listed multiplicity, is
bounded by its nonnegative smooth statistic through finite-sum algebra. -/
theorem huang_count_le_exceptional_statistic (b:HuangBump){g n:ℕ}
    (X:G.Moduli g n (fun _=>0))(t u:ℝ)(ht4:t < 1/4)(hu4:u < 1/4)(htu:t ≤ u)
    (ψ:ℝ→ℝ)(hψ:∀x,0 ≤ ψ x)
    (hone:∀ell,0 < ell → ell ≤ t → 1 ≤ ψ (exceptionalMultiplier b ell))
    (hzero:∀ell,u < ell → ell < 1/4 → ψ (exceptionalMultiplier b ell)=0) :
    (huangPositiveCount S X t:ℝ) ≤ exceptionalStatistic S b X ψ := by
  classical
  let st:=RH.finite_below g n X t ht4
  let su:=RH.finite_below g n X u hu4
  have hsub:st.toFinset ⊆ su.toFinset:=by
    intro j hj
    obtain ⟨ell,he,hel⟩:=st.mem_toFinset.mp hj
    exact su.mem_toFinset.mpr ⟨ell,he,hel.trans htu⟩
  rw [exceptionalStatistic_eq_finite_sum S RH b X ψ u hu4
    (fun ell _ hell hu=>hzero ell hu hell)]
  calc
    (huangPositiveCount S X t:ℝ)=∑_j∈st.toFinset,(1:ℝ):=by
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one,
        huangPositiveCount,Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ st]
    _ ≤ ∑j∈st.toFinset,exceptionalTerm S b X ψ j:=by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨ell,he,hel⟩:=st.mem_toFinset.mp hj
      have hp:=S.positive X j ell he
      have hTerm:exceptionalTerm S b X ψ j=ψ (exceptionalMultiplier b ell):=by
        delta exceptionalTerm
        rw [he]
        change (if 0 < ell ∧ ell < 1/4 then ψ (exceptionalMultiplier b ell) else 0)=_
        exact ite_eq_left ⟨hp,hel.trans_lt ht4⟩
      rw [hTerm]
      exact hone ell hp hel
    _ ≤ ∑j∈su.toFinset,exceptionalTerm S b X ψ j:=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _=>exceptionalTerm_nonneg S b X ψ hψ j)

end WP.V5.Spectral.ActualPrefix
