import Papers.WP.Proof.Spectral.V5NumericalDefinitions
import Papers.WP.Proof.Spectral.Huang.RawUpper.RawBinomialLower

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalMovingNumerics
open WP.V5.Task2.CriticalMoving WP.V5.Spectral Real

/-- The old numerical cutoff and Huang's literal real-floor cutoff agree. -/
theorem tailCutoff_eq_floor (g n : ℕ) :
    tailCutoff g n = ⌊(ambientFactorialIndex g n : ℝ) / (64 * (n + 1 : ℝ))⌋₊ := by
  have h := Nat.floor_div_eq_div (K := ℝ) (factorialIndex g n) (64 * (n + 1))
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
    tailCutoff, ambientFactorialIndex, factorialIndex] using h.symm

/-- Exact domain transport; no raw-tail estimate is assumed. -/
theorem criticalTailDomain_to_raw (g n R m : ℕ)
    (hd : CriticalTailDomain g n R m) :
    RawTailDomain g n m R (tailCutoff g n) := by
  rcases hd with ⟨hA,hgN,hN3,hD,ht,hlo,hhalf⟩
  change 128 * (R + m + 1) * (n + 1) ≤ g ∧ _
  refine ⟨hA,hgN,hN3,?_,ht,hlo,?_,tailCutoff_eq_floor g n⟩
  · change g + max m (R + 1) ≤ factorialIndex g n + 1
    have ht' : R + m + 1 ≤ g := by
      dsimp [tailOrder] at hA
      nlinarith
    have hDN : max m (R + 1) ≤ factorialIndex g n := by omega
    omega
  · change 2 * tailCutoff g n ≤ factorialIndex g n
    omega

/-- The scalar log cost uses only the source ranges on b, m, R and N. -/
theorem critical_deep_log_cost (g n R m b : ℕ)
    (hg : 3 ≤ g) (hm : 1 ≤ m) (hbm : b ≤ m + 2)
    (hd : CriticalTailDomain g n R m) :
    (R + 1 : ℝ) * log g + (n : ℝ) * log (b + 1 : ℝ) +
      2 * (b : ℝ) * log (factorialIndex g n + 1 : ℝ) ≤
        criticalDeepExponent g (n + 1) (tailOrder R m) := by
  let t := tailOrder R m
  have ht : 2 ≤ t := by dsimp [t,tailOrder]; omega
  have hrb : R + 1 + 2*b ≤ 4*t := by dsimp [t,tailOrder]; omega
  have hb3 : 2*b ≤ 3*t := by dsimp [t,tailOrder]; omega
  have hbt : b+1 ≤ 2*t := by dsimp [t,tailOrder]; omega
  have hg0 : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hlg : 0 ≤ log (g : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ g by omega))
  have hl4 : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
  have hlt : 0 ≤ log (2*(t : ℝ)) := log_nonneg (by exact_mod_cast (show 1 ≤ 2*t by omega))
  have hlb : log (b+1 : ℝ) ≤ log (2*(t : ℝ)) :=
    log_le_log (by positivity) (by exact_mod_cast hbt)
  have hlN : log (factorialIndex g n + 1 : ℝ) ≤ log 4 + log g := by
    have hN : (factorialIndex g n + 1 : ℝ) ≤ 4*(g : ℝ) := by
      exact_mod_cast (show factorialIndex g n + 1 ≤ 4*g by have := hd.2.2.1; omega)
    simpa only [log_mul (by norm_num : (4 : ℝ) ≠ 0) hg0.ne'] using
      log_le_log (by positivity) hN
  calc
    _ ≤ (R+1 : ℝ)*log g+(n : ℝ)*log (2*(t : ℝ))+2*(b : ℝ)*(log 4+log g) := by gcongr
    _ = ((R : ℝ)+1+2*b)*log g+(n : ℝ)*log (2*(t : ℝ))+2*(b : ℝ)*log 4 := by ring
    _ ≤ 4*(t : ℝ)*log g+(n+1 : ℝ)*log (2*(t : ℝ))+3*(t : ℝ)*log 4 := by
      have h₁ := mul_le_mul_of_nonneg_right (show (R : ℝ)+1+2*b ≤ 4*t by exact_mod_cast hrb) hlg
      have h₂ := mul_le_mul_of_nonneg_right (show 2*(b : ℝ) ≤ 3*t by exact_mod_cast hb3) hl4
      linarith
    _ = _ := rfl

/-- Exact replacement of the entire original J.33 scalar theorem. -/
theorem critical_deep_chain_proved (g n R m b : ℕ) (P : ℝ)
    (hg : 3 ≤ g) (hm : 1 ≤ m) (hb : 2 ≤ b) (hbm : b ≤ m + 2)
    (hP : 0 ≤ P) (hdomain : CriticalTailDomain g n R m) :
    (g : ℝ) ^ (R + 1) * P * (b + 1 : ℝ) ^ n *
        (factorialIndex g n + 1 : ℝ) ^ (2 * b) /
        (Nat.choose (factorialIndex g n) (tailCutoff g n) : ℝ) ≤
      P * exp (criticalDeepExponent g (n + 1) (tailOrder R m) -
        (factorialIndex g n : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ))) ∧
    P * exp (criticalDeepExponent g (n + 1) (tailOrder R m) -
        (factorialIndex g n : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ))) ≤
      P * exp (criticalDeepExponent g (n + 1) (tailOrder R m) -
        (g : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ))) := by
  have hg0 : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hden := RawUpper.raw_binomial_lower g n m R (tailCutoff g n)
    (criticalTailDomain_to_raw g n R m hdomain)
  have hcost := critical_deep_log_cost g n R m b hg hm hbm hdomain
  have hexp : (g : ℝ)^(R+1)*(b+1 : ℝ)^n*(factorialIndex g n+1 : ℝ)^(2*b) ≤
      exp (criticalDeepExponent g (n+1) (tailOrder R m)) := by
    calc
      _ = exp ((R+1 : ℝ)*log g+(n : ℝ)*log (b+1 : ℝ)+
          2*(b : ℝ)*log (factorialIndex g n+1 : ℝ)) := by
        rw [show (R+1 : ℝ) = ((R+1 : ℕ) : ℝ) by push_cast; rfl,
          show 2*(b : ℝ) = ((2*b : ℕ) : ℝ) by push_cast; rfl,
          exp_add, exp_add, exp_nat_mul, exp_nat_mul,
          exp_nat_mul, exp_log hg0, exp_log (by positivity), exp_log (by positivity)]
      _ ≤ _ := exp_le_exp.mpr hcost
  refine ⟨?_,?_⟩
  · have hh := div_le_div₀ (mul_nonneg hP (by positivity))
      (mul_le_mul_of_nonneg_left hexp hP) (exp_pos _ ) hden
    calc
      _ = (P*((g : ℝ)^(R+1)*(b+1 : ℝ)^n*(factorialIndex g n+1 : ℝ)^(2*b))) /
          (Nat.choose (factorialIndex g n) (tailCutoff g n) : ℝ) := by ring
      _ ≤ (P*exp (criticalDeepExponent g (n+1) (tailOrder R m))) /
          exp ((factorialIndex g n : ℝ)*log (64*(n+1 : ℝ))/(128*(n+1 : ℝ))) := hh
      _ = _ := by rw [exp_sub]; ring
  · apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hP
    have hN : (g : ℝ) ≤ factorialIndex g n := by exact_mod_cast hdomain.2.1
    have hl : 0 ≤ log (64*(n+1 : ℝ)) := (critical_log_pos (by norm_cast; omega)).le
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN hl)
      (by positivity : (0 : ℝ) ≤ 128*(n+1 : ℝ))
    linarith

end WP.V5.Stage1.CriticalMovingNumerics
