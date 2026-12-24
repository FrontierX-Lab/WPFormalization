import Papers.WP.Proof.Spectral.Huang.RawUpper.RawTailDomainDefinitions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.RawFollowup

/-- The exact exponential factor in J.4(iii), without replacing exp(2) by9. -/
theorem fixed_block_power_exp_two (d b : ℕ) (hb : b ≤ d+2) :
    (((d : ℝ)+4)/((d : ℝ)+3))^(2*b) ≤ Real.exp 2 := by
  have hx : 0 < (d : ℝ)+3 := by positivity
  have hbase : 1+1/((d : ℝ)+3) ≤ Real.exp (1/((d : ℝ)+3)) := by
    linarith [Real.add_one_le_exp (1/((d : ℝ)+3))]
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1+1/((d : ℝ)+3)) hbase (2*b)
  have hratio : ((d : ℝ)+4)/((d : ℝ)+3) = 1+1/((d : ℝ)+3) := by field_simp; ring
  rw [hratio]
  apply hpow.trans
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hb' : (b : ℝ) ≤ d+2 := by exact_mod_cast hb
  push_cast
  rw [mul_one_div]
  apply (div_le_iff₀ hx).mpr
  nlinarith

/-- The literal binomial scalar ratio from the local source cutoff budget. -/
theorem literal_near_ratio (N s d b : ℕ) (hs : 1 ≤ s) (hb : b ≤ d+2)
    (hbudget : 64*s*(d+1) ≤ N) :
    ((s : ℝ)^(d+2)*((d : ℝ)+4)^(2*b)/(N.choose (d+1) : ℝ)) /
      ((s : ℝ)^(d+1)*((d : ℝ)+3)^(2*b)/(N.choose d : ℝ)) ≤ Real.exp 2/63 := by
  have hdN : d < N := by nlinarith
  have hc0 : 0 < (N.choose d : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : d ≤ N)
  have hc1 : 0 < (N.choose (d+1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : d+1 ≤ N)
  have hNd : 0 < (N : ℝ)-(d : ℝ) := by
    have hh : (d : ℝ) < N := by exact_mod_cast hdN
    linarith
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hbudgetR : 64*(s : ℝ)*((d : ℝ)+1) ≤ N := by exact_mod_cast hbudget
  have hsmall : (s : ℝ)*((d : ℝ)+1)/((N : ℝ)-d) ≤ 1/63 := by
    apply (div_le_iff₀ hNd).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (show (0 : ℝ) ≤ (d : ℝ)+1 by positivity)]
  have hrec : (N.choose (d+1) : ℝ)*((d : ℝ)+1) =
      (N.choose d : ℝ)*((N : ℝ)-d) := by
    have hh : (N.choose (d+1) : ℝ)*((d+1 : ℕ) : ℝ) =
        (N.choose d : ℝ)*((N-d : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq N d
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : d ≤ N)] using hh
  have hid : (s : ℝ)^(d+2)*((d : ℝ)+4)^(2*b)/(N.choose (d+1) : ℝ) =
      ((s : ℝ)^(d+1)*((d : ℝ)+3)^(2*b)/(N.choose d : ℝ)) *
        ((s : ℝ)*((d : ℝ)+1)/((N : ℝ)-d)) *
          (((d : ℝ)+4)/((d : ℝ)+3))^(2*b) := by
    rw [div_pow]
    field_simp
    rw [show d+2=(d+1)+1 by omega,pow_succ]
    linear_combination -((s : ℝ)^(d+1)*(s : ℝ))*hrec
  have hfront : 0 < (s : ℝ)^(d+1)*((d : ℝ)+3)^(2*b)/(N.choose d : ℝ) := by positivity
  apply (div_le_iff₀ hfront).mpr
  rw [hid]
  have hmul := mul_le_mul hsmall (fixed_block_power_exp_two d b hb) (by positivity)
    (by norm_num : (0 : ℝ) ≤ 1/63)
  have hmul' : (s : ℝ)*((d : ℝ)+1)/((N : ℝ)-d) *
      (((d : ℝ)+4)/((d : ℝ)+3))^(2*b) ≤ Real.exp 2/63 := by
    simpa only [div_eq_mul_inv,one_mul,mul_comm] using hmul
  convert mul_le_mul_of_nonneg_left hmul' hfront.le using 1 <;> ring

theorem exp_two_div_sixtythree_lt_half : Real.exp 2/63 < 1/2 := by
  have h := Real.exp_one_lt_three
  have hp := Real.exp_pos (1 : ℝ)
  have he : Real.exp 2 < 9 := by
    rw [show (2 : ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith
  linarith

/-- Exact source clause on D<=d<J for the original RawTailDomain and its
literal n+1,N=2g+n-3,J cutoff. All positivity and binomial denominators are
proved internally; no ratio, tail bound or final error is a premise. -/
theorem literal_near_ratio_source_domain (g n m R J b d : ℕ)
    (hb : b ≤ m+2) (hd : RawTailDomain g n m R J)
    (hDd : max m (R+1) ≤ d) (hdJ : d < J) :
    let N := ambientFactorialIndex g n
    ((n+1 : ℝ)^(d+2)*((d : ℝ)+4)^(2*b)/(N.choose (d+1) : ℝ)) /
      ((n+1 : ℝ)^(d+1)*((d : ℝ)+3)^(2*b)/(N.choose d : ℝ)) ≤ Real.exp 2/63 ∧
        Real.exp 2/63 < 1/2 := by
  let N := ambientFactorialIndex g n
  have hJ : (J : ℝ) ≤ (N : ℝ)/(64*(n+1 : ℝ)) := by
    rw [hd.2.2.2.2.2.2.2]
    exact Nat.floor_le (by positivity)
  have hJd : (d : ℝ)+1 ≤ J := by exact_mod_cast (show d+1 ≤ J by omega)
  have hbudgetR : 64*(n+1 : ℝ)*((d : ℝ)+1) ≤ N := by
    have hh := (le_div_iff₀ (by positivity : (0 : ℝ)<64*(n+1 : ℝ))).mp hJ
    nlinarith
  have hbudget : 64*(n+1)*(d+1) ≤ N := by exact_mod_cast hbudgetR
  have hb' : b ≤ d+2 := by omega
  exact ⟨by simpa only [Nat.cast_add,Nat.cast_one] using literal_near_ratio N (n+1) d b (by omega) hb' hbudget,
    exp_two_div_sixtythree_lt_half⟩

end WP.V5.Spectral.RawFollowup
