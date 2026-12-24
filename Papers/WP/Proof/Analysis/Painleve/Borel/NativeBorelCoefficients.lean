import Mathlib

/-! The canonical Borel coefficients of the native CCH equation
`h'' + h'/x - h - h^2/2 - 392/(625*x^4) = 0`.
The Borel convention is `B(x^(-k)) = p^(k-1)/(k-1)!`.
All coefficients and the positive convergence radius are constructed from
the rational recursion, without any Painlevé analytic existence input. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace WP.Analysis.PainleveBorel

def betaWeight (n j : ℕ) : ℚ :=
  (j.factorial:ℚ)*(n-j).factorial/(n+1).factorial

def coefficientStep (u : ℕ → ℚ) (n : ℕ) : ℚ :=
  (n:ℚ)/(n+1)*u (n-1) -
    (1/2:ℚ)*∑ j ∈ Finset.range (n+1), u j*u (n-j)*betaWeight n j -
    if n = 2 then 196/1875 else 0

def coefficientTable : ℕ → ℕ → ℚ
  | 0 => fun _ => 0
  | n+1 => fun k => if k = n+1 then coefficientStep (coefficientTable n) n
      else coefficientTable n k

def coefficient (n : ℕ) : ℚ := coefficientTable n n

lemma coefficientTable_stable (n k : ℕ) (hk : k ≤ n) :
    coefficientTable n k = coefficient k := by
  induction n with
  | zero =>
    have he : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    by_cases he : k = n+1
    · subst k; rfl
    · simpa only [coefficientTable, he, ite_false] using ih (by omega)

lemma coefficient_recursion (n : ℕ) :
    coefficient (n+1) = coefficientStep coefficient n := by
  change coefficientTable (n+1) (n+1) = _
  simp only [coefficientTable, ite_true, coefficientStep]
  rw [coefficientTable_stable n (n-1) (by omega)]
  congr 3
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [coefficientTable_stable n j hjn,
    coefficientTable_stable n (n-j) (by omega)]

@[simp] lemma coefficient_zero : coefficient 0 = 0 := rfl

lemma coefficient_initial : coefficient 1 = 0 ∧ coefficient 2 = 0 ∧
    coefficient 3 = -196/1875 := by
  norm_num [coefficient, coefficientTable, coefficientStep, betaWeight,
    Finset.sum_range_succ]

lemma betaWeight_nonneg (n j : ℕ) : 0 ≤ betaWeight n j := by
  unfold betaWeight
  positivity

lemma betaWeight_le (n j : ℕ) (hj : j ≤ n) :
    betaWeight n j ≤ 1/((n:ℚ)+1) := by
  have hf : j.factorial*(n-j).factorial ≤ n.factorial := by
    have h := Nat.le_of_dvd (Nat.factorial_pos (j+(n-j)))
      (Nat.factorial_mul_factorial_dvd_factorial_add j (n-j))
    simpa only [Nat.add_sub_of_le hj] using h
  have hfQ : (j.factorial:ℚ)*(n-j).factorial ≤ n.factorial := by exact_mod_cast hf
  unfold betaWeight
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  apply (div_le_iff₀ (by positivity : (0:ℚ)<((n:ℚ)+1)*(n.factorial:ℚ))).mpr
  calc
    _ ≤ (n.factorial:ℚ) := hfQ
    _ = 1/((n:ℚ)+1)*(((n:ℚ)+1)*(n.factorial:ℚ)) := by field_simp

lemma coefficient_geometric_bound (n : ℕ) : |coefficient n| ≤ (2:ℚ)^n := by
  have htriangle (a b c : ℚ) : |a-b-c| ≤ |a|+|b|+|c| := by
    linarith [abs_sub (a-b) c, abs_sub a b]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => norm_num
    | succ n =>
      have hfirst : |(n:ℚ)/(n+1)*coefficient (n-1)| ≤ (2:ℚ)^n := by
        have hratio : |(n:ℚ)/(n+1)| ≤ 1 := by
          rw [abs_of_nonneg (by positivity)]
          apply (div_le_one (by positivity : (0:ℚ)<(n:ℚ)+1)).mpr
          linarith
        rw [abs_mul]
        calc
          _ ≤ 1*(2:ℚ)^(n-1) := mul_le_mul hratio (ih (n-1) (by omega))
            (abs_nonneg _) (by norm_num)
          _ ≤ (2:ℚ)^n := by
            rw [one_mul]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hterm (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
          |coefficient j*coefficient (n-j)*betaWeight n j| ≤
            (2:ℚ)^n/((n:ℚ)+1) := by
        have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [abs_mul, abs_mul, abs_of_nonneg (betaWeight_nonneg n j)]
        calc
          _ ≤ ((2:ℚ)^j*2^(n-j))*betaWeight n j :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (ih j (by omega)) (ih (n-j) (by omega))
                (abs_nonneg _) (by positivity)) (betaWeight_nonneg n j)
          _ = (2:ℚ)^n*betaWeight n j := by rw [← pow_add, Nat.add_sub_of_le hjn]
          _ ≤ (2:ℚ)^n*(1/((n:ℚ)+1)) :=
            mul_le_mul_of_nonneg_left (betaWeight_le n j hjn) (by positivity)
          _ = _ := by ring
      have hsum : |∑ j ∈ Finset.range (n+1),
          coefficient j*coefficient (n-j)*betaWeight n j| ≤ (2:ℚ)^n := by
        calc
          _ ≤ ∑ j ∈ Finset.range (n+1),
              |coefficient j*coefficient (n-j)*betaWeight n j| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range (n+1), (2:ℚ)^n/((n:ℚ)+1) :=
            Finset.sum_le_sum hterm
          _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]; field_simp
      have hforce : |(if n = 2 then 196/1875 else 0 : ℚ)| ≤ 1/2 := by
        split_ifs <;> norm_num
      have hhalf : |(1/2:ℚ)*∑ j ∈ Finset.range (n+1),
          coefficient j*coefficient (n-j)*betaWeight n j| ≤ (1/2:ℚ)*2^n := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℚ)≤1/2)]
        exact mul_le_mul_of_nonneg_left hsum (by norm_num)
      rw [coefficient_recursion, coefficientStep]
      calc
        _ ≤ (|(n:ℚ)/(n+1)*coefficient (n-1)| +
            |(1/2:ℚ)*∑ j ∈ Finset.range (n+1), coefficient j*coefficient (n-j)*betaWeight n j|) +
            |(if n = 2 then 196/1875 else 0 : ℚ)| := htriangle _ _ _
        _ ≤ (2:ℚ)^n + (1/2:ℚ)*2^n + 1/2 := by
          exact add_le_add (add_le_add hfirst hhalf) hforce
        _ ≤ (2:ℚ)^(n+1) := by
          rw [pow_succ]
          have hp : (1:ℚ) ≤ 2^n := one_le_pow₀ (by norm_num)
          linarith

lemma coefficient_unique (u : ℕ → ℚ) (hzero : u 0 = 0)
    (hrec : ∀ n, u (n+1) = coefficientStep u n) : u = coefficient := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coefficient_zero] using hzero
    | succ n =>
      rw [hrec, coefficient_recursion]
      unfold coefficientStep
      rw [ih (n-1) (by omega)]
      congr 3
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [ih j (by omega), ih (n-j) (by omega)]

end WP.Analysis.PainleveBorel
