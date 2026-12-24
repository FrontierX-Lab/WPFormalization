import Papers.WP.Proof.Spectral.Huang.RawUpper.RawTailDomainDefinitions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-! The literal near-sector scalar series, with fixed block count and no
supplied tail or ratio estimate. All inequalities are elementary. -/
noncomputable section
namespace WP.V5.Spectral.RawFollowup
open Finset

lemma fixed_block_power_exp_bound (d b : ℕ) (hb : b ≤ d + 2) :
    (((d : ℝ) + 4) / ((d : ℝ) + 3)) ^ (2*b) ≤ Real.exp 2 := by
  have hx : 0 < (d : ℝ) + 3 := by positivity
  have hbase : 1 + 1 / ((d : ℝ) + 3) ≤ Real.exp (1 / ((d : ℝ) + 3)) := by
    linarith [Real.add_one_le_exp (1 / ((d : ℝ) + 3))]
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + 1 / ((d : ℝ) + 3)) hbase (2*b)
  have he' : (1 + 1 / ((d : ℝ) + 3)) ^ (2*b) ≤ Real.exp 2 := by
    apply he.trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hb' : (b : ℝ) ≤ d + 2 := by exact_mod_cast hb
    push_cast
    rw [mul_one_div]
    apply (div_le_iff₀ hx).mpr
    nlinarith
  have hratio : ((d : ℝ)+4)/((d : ℝ)+3) = 1+1/((d : ℝ)+3) := by
    field_simp
    ring
  rw [hratio]
  exact he'

private lemma exp_two_le_nine : Real.exp 2 ≤ 9 := by
  have h := Real.exp_one_lt_three
  have hp := Real.exp_pos (1 : ℝ)
  rw [show (2 : ℝ) = 1+1 by norm_num, Real.exp_add]
  nlinarith

lemma near_ratio_lt_half : Real.exp 2 / 63 < (1/2 : ℝ) := by
  linarith [exp_two_le_nine]

lemma fixed_block_power_bound (d b : ℕ) (hb : b ≤ d + 2) :
    (((d : ℝ) + 4) / ((d : ℝ) + 3)) ^ (2*b) ≤ 9 :=
  (fixed_block_power_exp_bound d b hb).trans exp_two_le_nine

lemma finite_half_interval_aux (a : ℕ → ℝ) (D k : ℕ)
    (hstep : ∀ d : ℕ, D ≤ d → d < D+k → a (d+1) ≤ a d/2) :
    (∑ d ∈ Icc D (D+k), a d) ≤ 2*a D-a (D+k) := by
  induction k with
  | zero => simp only [Nat.add_zero, Icc_self, sum_singleton]; linarith
  | succ k ih =>
    have hi := ih (fun d hd hdk => hstep d hd (by omega))
    have hs := hstep (D+k) (by omega) (by omega)
    rw [show D + (k+1) = (D+k)+1 by omega, sum_Icc_succ_top (by omega : D ≤ D+k+1)]
    linarith

lemma finite_half_interval (a : ℕ → ℝ) (D J : ℕ)
    (ha : ∀ d, 0 ≤ a d)
    (hstep : ∀ d : ℕ, D ≤ d → d < J → a (d+1) ≤ a d/2) :
    (∑ d ∈ Icc D J, a d) ≤ 2*a D := by
  by_cases hDJ : D ≤ J
  · have ht := finite_half_interval_aux a D (J-D)
      (by intro d hd hdJ; apply hstep d hd; omega)
    rw [Nat.add_sub_of_le hDJ] at ht
    linarith [ha J]
  · rw [Icc_eq_empty_of_lt (by omega : J < D), sum_empty]
    exact mul_nonneg (by norm_num) (ha D)

lemma near_scalar_step_exact (N s J d b : ℕ) (hs : 1 ≤ s)
    (hJ : (J : ℝ) ≤ (N : ℝ)/(64*(s : ℝ)))
    (hJN : 2*J ≤ N) (hd : d < J) (hb : b ≤ d+2) :
    (s : ℝ)^(d+2) * ((d : ℝ)+4)^(2*b) / (N.choose (d+1) : ℝ) ≤
      (Real.exp 2 / 63) * ((s : ℝ)^(d+1) * ((d : ℝ)+3)^(2*b) / (N.choose d : ℝ)) := by
  have hdN : d < N := by omega
  have hc0 : 0 < (N.choose d : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : d ≤ N)
  have hc1 : 0 < (N.choose (d+1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : d+1 ≤ N)
  have hNd : 0 < (N : ℝ)-(d : ℝ) := by
    have hh : (d : ℝ) < N := by exact_mod_cast hdN
    linarith
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hdJ : (d : ℝ)+1 ≤ J := by exact_mod_cast (show d+1 ≤ J by omega)
  have hNJ := (le_div_iff₀ (show 0 < 64*(s : ℝ) by positivity)).mp hJ
  have hbudget : 64*(s : ℝ)*((d : ℝ)+1) ≤ N := by nlinarith
  have hsmall : (s : ℝ)*((d : ℝ)+1)/((N : ℝ)-d) ≤ 1/63 := by
    apply (div_le_iff₀ hNd).mpr
    have hdnon : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (show 0 ≤ (d : ℝ)+1 by positivity)]
  have hrec : (N.choose (d+1) : ℝ)*((d : ℝ)+1) =
      (N.choose d : ℝ)*((N : ℝ)-d) := by
    have hh : (N.choose (d+1) : ℝ)*((d+1:ℕ):ℝ) =
        (N.choose d : ℝ)*((N-d:ℕ):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N d
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : d ≤ N)] using hh
  have hid : (s : ℝ)^(d+2)*((d : ℝ)+4)^(2*b)/(N.choose (d+1) : ℝ) =
      ((s : ℝ)^(d+1)*((d : ℝ)+3)^(2*b)/(N.choose d : ℝ)) *
        ((s : ℝ)*((d : ℝ)+1)/((N : ℝ)-d)) *
        ((((d : ℝ)+4)/((d : ℝ)+3))^(2*b)) := by
    rw [div_pow]
    field_simp
    rw [show d+2 = (d+1)+1 by omega, pow_succ]
    linear_combination -((s : ℝ)^(d+1)*(s : ℝ))*hrec
  rw [hid,mul_assoc]
  have hfront : 0 ≤ (s : ℝ)^(d+1)*((d : ℝ)+3)^(2*b)/(N.choose d : ℝ) := by positivity
  have hmul := mul_le_mul hsmall (fixed_block_power_exp_bound d b hb) (by positivity)
    (by norm_num : (0 : ℝ) ≤ 1/63)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hmul hfront
    _ = _ := by ring

lemma near_scalar_step (N s J d b : ℕ) (hs : 1 ≤ s)
    (hJ : (J : ℝ) ≤ (N : ℝ)/(64*(s : ℝ)))
    (hJN : 2*J ≤ N) (hd : d < J) (hb : b ≤ d+2) :
    (s : ℝ)^(d+2) * ((d : ℝ)+4)^(2*b) / (N.choose (d+1) : ℝ) ≤
      ((s : ℝ)^(d+1) * ((d : ℝ)+3)^(2*b) / (N.choose d : ℝ))/2 := by
  refine (near_scalar_step_exact N s J d b hs hJ hJN hd hb).trans ?_
  exact (mul_le_mul_of_nonneg_right near_ratio_lt_half.le (by positivity)).trans_eq (by ring)

lemma near_initial_choose (g N D : ℕ) (hg : 1 ≤ g) (hD : g+D ≤ N+1) :
    (g : ℝ)^D / (D.factorial : ℝ) ≤ (N.choose D : ℝ) := by
  have hnat : g ≤ N+1-D := by omega
  have hpow : (g : ℝ)^D ≤ ((N+1-D : ℕ) : ℝ)^D :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnat) D
  exact (div_le_div_of_nonneg_right hpow (by positivity)).trans (Nat.pow_le_choose D N)

/-- Source J.4(iii): the full literal fixed-block near-sector scalar series. -/
theorem raw_near_scalar_series
    (g n m R J b : ℕ) (hg : 3 ≤ g) (hm : 1 ≤ m)
    (hb : b ≤ m + 2) (hd : RawTailDomain g n m R J) :
    let D := max m (R+1)
    (∑ d ∈ Finset.Icc D J,
       (n+1:ℝ)^(d+1) * (d+3:ℝ)^(2*b) /
         (Nat.choose (ambientFactorialIndex g n) d:ℝ)) ≤
      2 * (D+3:ℝ)^(2*b) * (D.factorial:ℝ) /
        (g:ℝ)^D * (n+1:ℝ)^(D+1) := by
  let D := max m (R+1)
  let N := ambientFactorialIndex g n
  let a : ℕ → ℝ := fun d => (n+1:ℝ)^(d+1)*(d+3:ℝ)^(2*b)/(N.choose d : ℝ)
  have hJ : (J : ℝ) ≤ (N : ℝ)/(64*(n+1:ℝ)) := by
    rw [hd.2.2.2.2.2.2.2]
    exact Nat.floor_le (by positivity)
  have htail : (∑ d ∈ Icc D J, a d) ≤ 2*a D := by
    apply finite_half_interval a D J (fun d => by dsimp [a]; positivity)
    intro d hDd hdJ
    have hb' : b ≤ d+2 := by dsimp [D] at hDd; omega
    have ht := near_scalar_step N (n+1) J d b (by omega) (by simpa only [Nat.cast_add, Nat.cast_one] using hJ)
      hd.2.2.2.2.2.2.1 hdJ hb'
    simpa only [a, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, show d+1+1=d+2 by omega, add_assoc, show (1:ℝ)+3=4 by norm_num] using ht
  have hD : g+D ≤ N+1 := hd.2.2.2.1
  have hDN : D ≤ N := by omega
  have hchoose := near_initial_choose g N D (by omega) hD
  have hgp : 0 < (g : ℝ)^D := pow_pos (by exact_mod_cast (show 0 < g by omega)) D
  have hinit : a D ≤ (D+3:ℝ)^(2*b)*(D.factorial:ℝ)/(g:ℝ)^D*(n+1:ℝ)^(D+1) := by
    have ht := div_le_div_of_nonneg_left
      (show 0 ≤ (n+1:ℝ)^(D+1)*(D+3:ℝ)^(2*b) by positivity)
      (div_pos hgp (by positivity : (0 : ℝ) < D.factorial)) hchoose
    apply ht.trans_eq
    field_simp
  exact htail.trans (by convert mul_le_mul_of_nonneg_left hinit (by norm_num : (0 : ℝ) ≤ 2) using 1; ring)

#print axioms raw_near_scalar_series
end WP.V5.Spectral.RawFollowup
