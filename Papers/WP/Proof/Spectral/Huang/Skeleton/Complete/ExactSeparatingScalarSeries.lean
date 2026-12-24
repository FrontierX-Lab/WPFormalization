import Papers.WP.Proof.Spectral.Huang.Skeleton.SeparatingPlainRatio
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.LiteralCompleteProof
open WP WP.External Finset Real RawFollowup

lemma exact_separating_scalar_series (g n r J : ℕ) (hg : 3 ≤ g)
    (hd : SeparatingRawDomain g n r J) :
    (∑d∈Icc r J,(n+1:ℝ)^(d+1)/(Nat.choose (ambientFactorialIndex g n) d:ℝ)) ≤
      2*(r.factorial:ℝ)/(g:ℝ)^r*(n+1:ℝ)^(r+1) := by
  let N := ambientFactorialIndex g n
  let a : ℕ → ℝ := fun d => (n+1:ℝ)^(d+1)/(N.choose d:ℝ)
  have htail : (∑d∈Icc r J,a d) ≤ 2*a r := by
    apply finite_half_interval a r J (fun d=>by dsimp [a];positivity)
    intro d hdr hdJ
    have hr := LiteralSeparatingProof.source_separating_plain_ratio g n r J d hd hdr hdJ
    have hdN : d ≤ N := by have hj:=hd.2.2.2.2.2.2.1;omega
    have hc : 0 < (N.choose d:ℝ) := by exact_mod_cast Nat.choose_pos hdN
    have ha : 0 < a d := by dsimp [a];positivity
    have hratio : a (d+1)/a d ≤ 1/2 := by
      apply le_trans _ (by norm_num : (1/63:ℝ) ≤ 1/2)
      exact hr
    have hh := (div_le_iff₀ ha).mp hratio
    convert hh using 1
    ring
  have hc := near_initial_choose g N r (by omega) hd.2.2.2.1
  have hgp : 0 < (g:ℝ)^r := pow_pos (by exact_mod_cast (show 0<g by omega)) r
  have hinit : a r ≤ (r.factorial:ℝ)/(g:ℝ)^r*(n+1:ℝ)^(r+1) := by
    have hh := div_le_div_of_nonneg_left (show 0 ≤ (n+1:ℝ)^(r+1) by positivity)
      (div_pos hgp (by positivity : (0:ℝ)<r.factorial)) hc
    apply hh.trans_eq
    field_simp
  exact htail.trans (by
    convert mul_le_mul_of_nonneg_left hinit (by norm_num : (0:ℝ) ≤ 2) using 1
    ring)

end WP.V5.Spectral.LiteralCompleteProof
