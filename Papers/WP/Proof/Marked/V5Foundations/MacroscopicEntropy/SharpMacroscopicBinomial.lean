import Papers.WP.Proof.Weighted.V5Foundations.SharpBinomialPeak
/-! Sharp entropy in the actual integer binomial coefficient, obtained from
an already proved square-root peak bound; no asymptotic input is deferred. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsMacroscopicEntropyProof
open WP.V5.FoundationsLabelEntropyProof Set Filter
open scoped Topology

lemma binomial_mean_entropy_identity (N k:ℕ) (hk:1 ≤ k) (hNk:k < N) :
    let x := (k:ℝ)/(N-k:ℕ)
    (N:ℝ)*Real.log (1+x)-(k:ℝ)*Real.log x =
      -(N:ℝ)*((k:ℝ)/(N:ℝ)*Real.log ((k:ℝ)/(N:ℝ))+
        (1-(k:ℝ)/(N:ℝ))*Real.log (1-(k:ℝ)/(N:ℝ))) := by
  dsimp only
  have hkp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hnp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlp : (0:ℝ) < (N-k:ℕ) := by exact_mod_cast (show 0 < N-k by omega)
  have hsum : 1+(k:ℝ)/(N-k:ℕ)=(N:ℝ)/(N-k:ℕ) := by
    rw [Nat.cast_sub hNk.le]
    field_simp [show (N:ℝ)-(k:ℝ)≠0 by exact sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hNk))]
    ring
  have hdiff : 1-(k:ℝ)/(N:ℝ)=(N-k:ℕ)/(N:ℝ) := by
    rw [Nat.cast_sub hNk.le]
    field_simp
  rw [hsum,hdiff,Real.log_div hnp.ne' hlp.ne',Real.log_div hkp.ne' hlp.ne',
    Real.log_div hkp.ne' hnp.ne',Real.log_div hlp.ne' hnp.ne',Nat.cast_sub hNk.le]
  field_simp
  ring

lemma log_choose_entropy_lower (N k:ℕ) (hk:1 ≤ k) (hN:2*k ≤ N) :
    -(N:ℝ)*((k:ℝ)/(N:ℝ)*Real.log ((k:ℝ)/(N:ℝ))+
      (1-(k:ℝ)/(N:ℝ))*Real.log (1-(k:ℝ)/(N:ℝ)))-
        3-Real.log ((k:ℝ)+1)/2 ≤ Real.log (N.choose k:ℝ) := by
  let x := (k:ℝ)/(N-k:ℕ)
  have hkn : k < N := by omega
  have hxp : 0 < x := by
    dsimp [x]
    exact div_pos (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast (show 0 < N-k by omega))
  have hchoose : (0:ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hkn.le
  have hp := binomialWeight_mean_sqrt_lower N k hk hN
  change (1+x)^N ≤ Real.exp 3*Real.sqrt ((k:ℝ)+1)*WP.binomialWeight N x k at hp
  have hl := Real.log_le_log (by positivity : (0:ℝ) < (1+x)^N) hp
  rw [Real.log_pow,Real.log_mul (by positivity) (by unfold WP.binomialWeight;positivity),
    Real.log_mul (Real.exp_ne_zero 3) (by positivity),Real.log_exp,
    Real.log_sqrt (by positivity : (0:ℝ) ≤ (k:ℝ)+1),WP.binomialWeight,
    Real.log_mul hchoose.ne' (by positivity),Real.log_pow] at hl
  have he := binomial_mean_entropy_identity N k hk hkn
  change (N:ℝ)*Real.log (1+x)-(k:ℝ)*Real.log x = _ at he
  linarith

lemma log_choose_two_genus_entropy (g j:ℕ) (hj:1 ≤ j) (hjg:2*j ≤ g) :
    2*(g:ℝ)*(-((j:ℝ)/(g:ℝ))*Real.log ((j:ℝ)/(g:ℝ))-
      (1-(j:ℝ)/(g:ℝ))*Real.log (1-(j:ℝ)/(g:ℝ)))-
      3-Real.log (2*(j:ℝ)+1)/2 ≤ Real.log ((2*g).choose (2*j):ℝ) := by
  have hl := log_choose_entropy_lower (2*g) (2*j) (by omega) (by omega)
  have hratio : ((2*j:ℕ):ℝ)/(2*g:ℕ)=(j:ℝ)/(g:ℝ) := by push_cast;field_simp
  rw [hratio] at hl
  push_cast at hl
  nlinarith

end WP.V5.FoundationsMacroscopicEntropyProof
