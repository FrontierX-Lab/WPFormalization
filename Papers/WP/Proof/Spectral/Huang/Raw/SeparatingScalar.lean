import Mathlib

noncomputable section
namespace WP.V5.Spectral.RawFollowup

theorem choose_le_of_between (N J d : ℕ) (hJd : J ≤ d) (hdJ : d ≤ N-J) :
    Nat.choose N J ≤ Nat.choose N d := by
  have hmono : ∀ k : ℕ, J ≤ k → k ≤ N/2 → Nat.choose N J ≤ Nat.choose N k := by
    intro k hk
    induction hk with
    | refl => intro _; exact le_rfl
    | @step k hk ih =>
      intro hhalf
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have hdN : d ≤ N := by omega
  by_cases hsmall : d ≤ N-d
  · exact hmono d hJd (by omega)
  · have hsym := Nat.choose_symm hdN
    rw [←hsym]
    exact hmono (N-d) (by omega) (by omega)

lemma factorial_split_side (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (((a-1).factorial:ℝ)*((b-1).factorial:ℝ))/((a+b-1).factorial:ℝ) =
      1/(a:ℝ)/(Nat.choose (a+b-1) a:ℝ) := by
  have han : a ≤ a+b-1 := by omega
  have he := Nat.choose_mul_factorial_mul_factorial han
  rw [show a+b-1-a=b-1 by omega] at he
  have hpred := Nat.mul_factorial_pred (by omega : a ≠ 0)
  have hc : (Nat.choose (a+b-1) a:ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero han
  have hanp : (a:ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hfac : ((a+b-1).factorial:ℝ) ≠ 0 := by positivity
  have heR : (Nat.choose (a+b-1) a:ℝ)*(a.factorial:ℝ)*((b-1).factorial:ℝ) =
      ((a+b-1).factorial:ℝ) := by exact_mod_cast he
  have hpredR : (a:ℝ)*((a-1).factorial:ℝ) = (a.factorial:ℝ) := by exact_mod_cast hpred
  rw [←hpredR] at heR
  field_simp [hc,hanp,hfac]
  nlinarith [heR]

theorem separating_factorial_binomial (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (((a-1).factorial:ℝ)*((b-1).factorial:ℝ))/((a+b-1).factorial:ℝ) =
      1/((min a b:ℕ):ℝ)/(Nat.choose (a+b-1) (min a b):ℝ) := by
  by_cases hab : a ≤ b
  · simpa only [min_eq_left hab] using factorial_split_side a b ha hb
  · have hh := factorial_split_side b a hb ha
    simpa only [min_eq_right (le_of_not_ge hab),Nat.add_comm,mul_comm] using hh

end WP.V5.Spectral.RawFollowup
