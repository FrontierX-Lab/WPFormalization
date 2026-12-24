import Papers.WP.Proof.Spectral.Huang.Raw.DeficitBookkeeping
import Papers.WP.Proof.Spectral.Huang.RawUpper.RawBinomialLower

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.LiteralSkeletonProof
open WP WP.External Finset RawFollowup

/-- The unique exterior block forces the actual deficit to equal carrier
complexity; this is an Euler identity, not a vanishing tail premise. -/
theorem singleton_actual_deficit {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (hg : 2 ≤ g)
    (hst : 3 ≤ 2*h₀+a₀+k) (hb : p.blocks.card=1) :
    q.deficit = carrierComplexity h₀ a₀ k := by
  classical
  have hc : (univ : Finset p.Block).card ≤ 1 := by simpa only [card_univ,Fintype.card_coe,hb] using (le_refl (1:ℕ))
  have he (B : p.Block) : B=largestBlock q :=
    Finset.card_le_one_iff.mp hc (mem_univ B) (mem_univ (largestBlock q))
  have hs : (∑ B : p.Block,q.factorialIndex B)=q.factorialIndex (largestBlock q) := by
    apply sum_eq_single (largestBlock q)
    · intro B _ hne
      exact False.elim (hne (he B))
    · simp
  have hbudget := factorial_budget_N q hg hst
  have hi := largest_deficit_identity q hg hst
  rw [hs,hb] at hbudget
  omega

/-- Source J.4(iv): the singleton-block deep sector is literally empty,
including its truncation and all finite genera/cusp counts in the source domain. -/
theorem singleton_deep_tail_eq_zero {P : PsiTheory} (G : WeilPeterssonGeometry P)
    {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ R J : ℕ)
    (hg : 2 ≤ g) (hst : 3 ≤ 2*h₀+a₀+k) (hb : p.blocks.card=1)
    (hJ : carrierComplexity h₀ a₀ k ≤ J) :
    patternDeepTail G p g n h₀ a₀ R J = 0 := by
  classical
  unfold patternDeepTail
  apply sum_eq_zero
  intro q _
  have hd := singleton_actual_deficit q hg hst hb
  have hnot : ¬(R+1 ≤ q.deficit ∧ J<q.deficit) := by omega
  simp only [ite_eq_right hnot]

/-- The complete literal two-step binomial chain, before any logarithmic
compression. No estimate on a tail is an input. -/
theorem exact_deep_binomial_chain (g n m R J : ℕ) (hd : RawTailDomain g n m R J) :
    (64*(n+1:ℝ))^J ≤ (Nat.choose (ambientFactorialIndex g n) J:ℝ) ∧
      Real.exp ((ambientFactorialIndex g n:ℝ)*Real.log (64*(n+1:ℝ))/
        (128*(n+1:ℝ))) ≤ (64*(n+1:ℝ))^J := by
  have hs : (0:ℝ) < 64*(n+1:ℝ) := by positivity
  have hupper : (J:ℝ) ≤ (ambientFactorialIndex g n:ℝ)/(64*(n+1:ℝ)) := by
    rw [hd.2.2.2.2.2.2.2]
    exact Nat.floor_le (by positivity)
  have hpow := RawUpper.real_pow_le_choose_of_mul_le (64*(n+1:ℝ))
    (by nlinarith [Nat.cast_nonneg (α:=ℝ) n]) (ambientFactorialIndex g n) J
    (by simpa only [mul_comm] using (le_div_iff₀ hs).mp hupper)
  have hlog : 0 ≤ Real.log (64*(n+1:ℝ)) := Real.log_nonneg (by
    nlinarith [Nat.cast_nonneg (α:=ℝ) n])
  have hlow := mul_le_mul_of_nonneg_right hd.2.2.2.2.2.1 hlog
  refine ⟨hpow,?_⟩
  calc
    _ ≤ Real.exp ((J:ℝ)*Real.log (64*(n+1:ℝ))) := by
      apply Real.exp_le_exp.mpr
      convert hlow using 1
      ring
    _ = _ := by rw [Real.exp_nat_mul,Real.exp_log hs]

end WP.V5.Spectral.LiteralSkeletonProof
