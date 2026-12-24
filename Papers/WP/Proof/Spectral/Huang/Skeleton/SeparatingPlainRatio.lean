import Papers.WP.Proof.Spectral.Huang.SeparatingSource.SeparatingSourceDomain

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.LiteralSeparatingProof
open WP WP.External Finset RawFollowup

/-- The exact source separating scalar ratio, with no exp(2) factor. -/
theorem plain_binomial_scalar_ratio (N s d : ℕ) (hs : 1 ≤ s)
    (hbudget : 64*s*(d+1) ≤ N) :
    ((s:ℝ)^(d+2)/(N.choose (d+1):ℝ))/
      ((s:ℝ)^(d+1)/(N.choose d:ℝ)) ≤ 1/63 := by
  have hdN : d < N := by nlinarith
  have hc0 : 0 < (N.choose d:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : d≤N)
  have hc1 : 0 < (N.choose (d+1):ℝ) := by exact_mod_cast Nat.choose_pos (by omega : d+1≤N)
  have hNd : 0 < (N:ℝ)-d := by
    have hdR : (d:ℝ) < N := by exact_mod_cast hdN
    linarith
  have hs0 : 0 < (s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hbudgetR : 64*(s:ℝ)*((d:ℝ)+1) ≤ N := by exact_mod_cast hbudget
  have hsmall : (s:ℝ)*((d:ℝ)+1)/((N:ℝ)-d) ≤ 1/63 := by
    apply (div_le_iff₀ hNd).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (show (0:ℝ)≤(d:ℝ)+1 by positivity)]
  have hrec : (N.choose (d+1):ℝ)*((d:ℝ)+1) = (N.choose d:ℝ)*((N:ℝ)-d) := by
    have hh : (N.choose (d+1):ℝ)*((d+1:ℕ):ℝ) =
        (N.choose d:ℝ)*((N-d:ℕ):ℝ) := by exact_mod_cast Nat.choose_succ_right_eq N d
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : d≤N)] using hh
  have hid : (s:ℝ)^(d+2)/(N.choose (d+1):ℝ) =
      ((s:ℝ)^(d+1)/(N.choose d:ℝ))*((s:ℝ)*((d:ℝ)+1)/((N:ℝ)-d)) := by
    field_simp
    rw [show d+2=(d+1)+1 by omega,pow_succ]
    linear_combination -((s:ℝ)^(d+1)*(s:ℝ))*hrec
  have hfront : 0 < (s:ℝ)^(d+1)/(N.choose d:ℝ) := by positivity
  apply (div_le_iff₀ hfront).mpr
  rw [hid]
  convert mul_le_mul_of_nonneg_left hsmall hfront.le using 1
  ring

/-- The source t=r domain, including the exact floor cutoff and no 128(r+1)s
surrogate. The lower bound r<=d is retained as printed. -/
theorem source_separating_plain_ratio (g n r J d : ℕ)
    (hd : SeparatingRawDomain g n r J) (_hrd : r ≤ d) (hdJ : d<J) :
    ((n+1:ℝ)^(d+2)/(Nat.choose (ambientFactorialIndex g n) (d+1):ℝ))/
      ((n+1:ℝ)^(d+1)/(Nat.choose (ambientFactorialIndex g n) d:ℝ)) ≤ 1/63 := by
  have hJ : (J:ℝ) ≤ (ambientFactorialIndex g n:ℝ)/(64*(n+1:ℝ)) := by
    rw [hd.2.2.2.2.2.2.2]
    exact Nat.floor_le (by positivity)
  have hds : (d:ℝ)+1 ≤ J := by exact_mod_cast (show d+1≤J by omega)
  have hbudget : 64*(n+1)*(d+1) ≤ ambientFactorialIndex g n := by
    have hh := (le_div_iff₀ (by positivity : (0:ℝ)<64*(n+1:ℝ))).mp hJ
    exact_mod_cast (show 64*(n+1:ℝ)*((d:ℝ)+1) ≤ ambientFactorialIndex g n by nlinarith)
  simpa only [Nat.cast_add,Nat.cast_one] using
    plain_binomial_scalar_ratio (ambientFactorialIndex g n) (n+1) d (by omega) hbudget

end WP.V5.Spectral.LiteralSeparatingProof
