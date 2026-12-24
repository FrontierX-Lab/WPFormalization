import Papers.WP.Proof.Analysis.Painleve.Borel.NativeBorelCoefficients

/-! The constructed Borel table is the coefficientwise inverse Borel
transform of the original native differential equation, with its exact
392/625 forcing. This is a formal identity, not an asymptotic-existence claim. -/
noncomputable section
namespace WP.Analysis.PainleveBorel

def nativeCoefficient : ℕ → ℚ
  | 0 => 0
  | n+1 => (n.factorial:ℚ)*coefficient n

@[simp] lemma nativeCoefficient_zero : nativeCoefficient 0 = 0 := rfl
@[simp] lemma nativeCoefficient_succ (n : ℕ) :
    nativeCoefficient (n+1) = (n.factorial:ℚ)*coefficient n := rfl

lemma native_linear_term (n : ℕ) :
    ((n+1).factorial:ℚ)*((n:ℚ)/(n+1)*coefficient (n-1)) =
      (n:ℚ)^2*nativeCoefficient n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [nativeCoefficient_succ, Nat.succ_sub_one, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    field_simp

lemma native_quadratic_term (n : ℕ) :
    ((n+1).factorial:ℚ)*(∑ j ∈ Finset.range (n+1),
      coefficient j*coefficient (n-j)*betaWeight n j) =
        ∑ j ∈ Finset.range (n+1), nativeCoefficient (j+1)*nativeCoefficient (n+1-j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [show n+1-j = (n-j)+1 by omega, nativeCoefficient_succ,
    nativeCoefficient_succ]
  unfold betaWeight
  have hn : ((n+1).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n+1)
  field_simp

lemma native_forcing_term (n : ℕ) :
    ((n+1).factorial:ℚ)*(if n = 2 then 196/1875 else 0) =
      if n = 2 then 392/625 else 0 := by
  by_cases hn : n = 2
  · subst n; norm_num
  · simp [hn]

/-- The exact coefficient equation of
`t^4 F''(t) + t^3 F'(t) - F(t) - F(t)^2/2 - (392/625)*t^4 = 0`,
equivalently the original native ODE under `t=1/x`. -/
theorem nativeCoefficient_recursion (n : ℕ) :
    nativeCoefficient (n+2) = (n:ℚ)^2*nativeCoefficient n -
      (1/2:ℚ)*∑ j ∈ Finset.range (n+1),
        nativeCoefficient (j+1)*nativeCoefficient (n+1-j) -
      if n = 2 then 392/625 else 0 := by
  rw [show n+2 = (n+1)+1 by omega, nativeCoefficient_succ,
    coefficient_recursion, coefficientStep, mul_sub, mul_sub]
  rw [native_linear_term, mul_left_comm _ (1/2:ℚ),
    native_quadratic_term, native_forcing_term]

lemma nativeCoefficient_initial : nativeCoefficient 0 = 0 ∧ nativeCoefficient 1 = 0 ∧
    nativeCoefficient 2 = 0 ∧ nativeCoefficient 3 = 0 ∧
    nativeCoefficient 4 = -392/625 := by
  rcases coefficient_initial with ⟨h1,h2,h3⟩
  norm_num [nativeCoefficient, coefficient_zero, h1, h2, h3]

/-- A low-order normalization check directly distinguishing the native ODE
from the printed linear convolution term in CCH Eq. (64). -/
lemma nativeCoefficient_six : nativeCoefficient 6 = 16*nativeCoefficient 4 := by
  norm_num [nativeCoefficient, coefficient, coefficientTable, coefficientStep,
    betaWeight, Finset.sum_range_succ]

lemma borelCoefficient_five : coefficient 5 = (4/5:ℚ)*coefficient 3 := by
  norm_num [coefficient, coefficientTable, coefficientStep, betaWeight,
    Finset.sum_range_succ]

end WP.Analysis.PainleveBorel
