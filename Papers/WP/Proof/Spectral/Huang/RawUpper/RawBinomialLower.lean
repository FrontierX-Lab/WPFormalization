import Papers.WP.Proof.Spectral.Huang.RawUpper.RawTailDomainDefinitions

/-! The full elementary binomial lower bound on literal RawTailDomain.
This file uses neither a volume estimate nor an admitted Huang raw theorem. -/
noncomputable section
namespace WP.V5.Spectral.RawUpper
open Real

lemma real_pow_le_choose_of_mul_le (a : ℝ) (ha : 1 ≤ a) (N J : ℕ)
    (h : a*(J:ℝ) ≤ N) : a^J ≤ (Nat.choose N J:ℝ) := by
  induction J generalizing N with
  | zero => simp
  | succ j ih =>
    cases N with
    | zero =>
      have hj : (0:ℝ) < ((j+1:ℕ):ℝ) := by positivity
      have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
      exact False.elim (not_le_of_gt (mul_pos ha' hj) (by simpa using h))
    | succ N =>
      have hred : a*(j:ℝ) ≤ N := by push_cast at h; nlinarith
      have hi := ih N hred
      have hrec : ((N+1:ℕ):ℝ)*(Nat.choose N j:ℝ) =
          (Nat.choose (N+1) (j+1):ℝ)*((j+1:ℕ):ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq N j
      have hj : (0:ℝ) < ((j+1:ℕ):ℝ) := by positivity
      apply (mul_le_mul_iff_left₀ hj).mp
      calc
        a^(j+1)*((j+1:ℕ):ℝ) = (a*((j+1:ℕ):ℝ))*a^j := by rw [pow_succ]; ring
        _ ≤ ((N+1:ℕ):ℝ)*a^j := mul_le_mul_of_nonneg_right h (by positivity)
        _ ≤ ((N+1:ℕ):ℝ)*(Nat.choose N j:ℝ) :=
          mul_le_mul_of_nonneg_left hi (by positivity)
        _ = _ := hrec

/-- Source Appendix H's complete C-free binomial estimate, including n=0. -/
theorem raw_binomial_lower (g n m R J : ℕ) (hd : RawTailDomain g n m R J) :
    Real.exp ((ambientFactorialIndex g n:ℝ)*Real.log (64*(n+1:ℝ))/
      (128*(n+1:ℝ))) ≤ (Nat.choose (ambientFactorialIndex g n) J:ℝ) := by
  have hs : (0:ℝ) < 64*(n+1:ℝ) := by positivity
  have hupper : (J:ℝ) ≤ (ambientFactorialIndex g n:ℝ)/(64*(n+1:ℝ)) := by
    rw [hd.2.2.2.2.2.2.2]
    exact Nat.floor_le (by positivity)
  have hpow := real_pow_le_choose_of_mul_le (64*(n+1:ℝ)) (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
    (ambientFactorialIndex g n) J (by
      have h := (le_div_iff₀ hs).mp hupper
      nlinarith)
  have hlog : 0 ≤ Real.log (64*(n+1:ℝ)) :=
    (critical_log_pos (by norm_num : (1:ℝ) ≤ n+1)).le
  have hlow := mul_le_mul_of_nonneg_right hd.2.2.2.2.2.1 hlog
  calc
    _ ≤ Real.exp ((J:ℝ)*Real.log (64*(n+1:ℝ))) := by
      apply Real.exp_le_exp.mpr
      convert hlow using 1; ring
    _ = (64*(n+1:ℝ))^J := by rw [Real.exp_nat_mul, Real.exp_log hs]
    _ ≤ _ := hpow

end WP.V5.Spectral.RawUpper
