import Papers.WP.Proof.Weighted.LabelEntropy
import Mathlib.Analysis.SpecialFunctions.Stirling
/-! A square-root binomial peak bound from Mathlib's proved Stirling sequence.
No local-limit or factorial estimate is deferred. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsLabelEntropyProof
open Set Filter
open scoped Topology

lemma positive_stirling_log_bounds (n:ℕ) (hn:1≤n) :
    0≤Real.log (Stirling.stirlingSeq n) ∧ Real.log (Stirling.stirlingSeq n)≤1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  constructor
  · have hp : (1:ℝ)≤Real.sqrt Real.pi := (Real.le_sqrt (by norm_num) Real.pi_pos.le).mpr (by nlinarith [Real.pi_gt_three])
    exact Real.log_nonneg (hp.trans (Stirling.sqrt_pi_le_stirlingSeq (by omega)))
  · have he := Stirling.log_stirlingSeq'_antitone (Nat.zero_le j)
    change Real.log (Stirling.stirlingSeq (j+1))≤Real.log (Stirling.stirlingSeq 1) at he
    rw [Stirling.stirlingSeq_one,Real.log_div (Real.exp_ne_zero 1) (by positivity),
      Real.log_exp,Real.log_sqrt (by norm_num : (0:ℝ)≤2)] at he
    linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)]

lemma log_factorial_stirling_exact (n:ℕ) (hn:1≤n) :
    Real.log (n.factorial:ℝ)=Real.log (Stirling.stirlingSeq n)+
      (Real.log 2+Real.log (n:ℝ))/2+(n:ℝ)*(Real.log (n:ℝ)-1) := by
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have he := Stirling.log_stirlingSeq_formula n
  rw [Real.log_div hp.ne' (Real.exp_ne_zero 1),Real.log_exp,
    Real.log_mul (by norm_num : (2:ℝ)≠0) hp.ne'] at he
  linarith

lemma log_choose_exact (N k:ℕ) (hk:k≤N) :
    Real.log (N.choose k:ℝ)=Real.log (N.factorial:ℝ)-Real.log (k.factorial:ℝ)-
      Real.log ((N-k).factorial:ℝ) := by
  have hp : (0:ℝ)<N.choose k := by exact_mod_cast Nat.choose_pos hk
  have he : (N.choose k:ℝ)*(k.factorial:ℝ)*((N-k).factorial:ℝ)=(N.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hl := congrArg Real.log he
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hp.ne' (by positivity)] at hl
  linarith

lemma binomial_peak_log_exact (N k:ℕ) (hk:1≤k) (hN:2*k≤N) :
    let x := (k:ℝ)/(N-k:ℕ)
    Real.log ((1+x)^N/binomialWeight N x k)=
      Real.log (Stirling.stirlingSeq k)+Real.log (Stirling.stirlingSeq (N-k))-
        Real.log (Stirling.stirlingSeq N)+
        (Real.log 2+Real.log (k:ℝ)+Real.log (N-k:ℕ)-Real.log (N:ℝ))/2 := by
  dsimp only
  have hkn : k≤N := by omega
  have hkp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hlp : (0:ℝ)<(N-k:ℕ) := by exact_mod_cast (show 0<N-k by omega)
  have hnp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hch : (0:ℝ)<N.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hb : 1+(k:ℝ)/(N-k:ℕ)=(N:ℝ)/(N-k:ℕ) := by
    field_simp
    rw [Nat.cast_sub hkn]
    ring
  rw [Real.log_div (by positivity) (by unfold binomialWeight;positivity),binomialWeight,
    Real.log_mul hch.ne' (by positivity),Real.log_pow,Real.log_pow,hb,
    Real.log_div hnp.ne' hlp.ne',Real.log_div hkp.ne' hlp.ne',log_choose_exact N k hkn,
    log_factorial_stirling_exact N (by omega),log_factorial_stirling_exact k hk,
    log_factorial_stirling_exact (N-k) (by omega),Nat.cast_sub hkn]
  ring

lemma binomialWeight_mean_sqrt_lower (N k:ℕ) (hk:1≤k) (hN:2*k≤N) :
    (1+(k:ℝ)/(N-k:ℕ))^N≤
      Real.exp 3*Real.sqrt ((k:ℝ)+1)*binomialWeight N ((k:ℝ)/(N-k:ℕ)) k := by
  let x := (k:ℝ)/(N-k:ℕ)
  have hkn : k≤N := by omega
  have hkp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hlp : (0:ℝ)<(N-k:ℕ) := by exact_mod_cast (show 0<N-k by omega)
  have hnp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hwp : 0<binomialWeight N x k := by
    have hch : (0:ℝ)<N.choose k := by exact_mod_cast Nat.choose_pos hkn
    dsimp [binomialWeight,x]
    positivity
  have hQp : 0<(1+x)^N/binomialWeight N x k := by positivity
  have hlog := binomial_peak_log_exact N k hk hN
  change Real.log ((1+x)^N/binomialWeight N x k)=_ at hlog
  have hSk := positive_stirling_log_bounds k hk
  have hSl := positive_stirling_log_bounds (N-k) (by omega)
  have hSn := positive_stirling_log_bounds N (by omega)
  have hlN : Real.log (N-k:ℕ)≤Real.log (N:ℝ) :=
    Real.log_le_log hlp (by exact_mod_cast Nat.sub_le N k)
  have hk1 : Real.log (k:ℝ)≤Real.log ((k:ℝ)+1) := Real.log_le_log hkp (by linarith)
  have htwo : Real.log (2:ℝ)≤2 := (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by norm_num)
  have hupper : Real.log ((1+x)^N/binomialWeight N x k)≤
      Real.log (Real.exp 3*Real.sqrt ((k:ℝ)+1)) := by
    rw [Real.log_mul (Real.exp_ne_zero 3) (by positivity),Real.log_exp,
      Real.log_sqrt (by positivity : (0:ℝ)≤(k:ℝ)+1)]
    linarith
  have he := (Real.log_le_log_iff hQp (by positivity)).mp hupper
  exact (div_le_iff₀ hwp).mp he

end WP.V5.FoundationsLabelEntropyProof
