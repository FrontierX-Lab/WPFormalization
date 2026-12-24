import Papers.WP.Proof.HigherOrder.PainleveFormalRecurrences

/-! The actual canonical scalar sequence in the IZ normalization, and its
positive-index uniqueness. No intersection-number or analytic Painleve input
is used in this algebraic identification. -/
noncomputable section
namespace WP.Analysis

open WP.HigherOrder
open scoped BigOperators

/-- The IZ normalization of the actual rational zero-instanton coefficients. -/
def izCanonicalCoefficient (g : ℕ) : ℝ :=
  -(4 : ℝ) ^ g * (zeroInstantonCoefficient g : ℝ)

@[simp] theorem izCanonicalCoefficient_zero : izCanonicalCoefficient 0 = -1 := by
  norm_num [izCanonicalCoefficient]

@[simp] theorem izCanonicalCoefficient_one : izCanonicalCoefficient 1 = 1 / 12 := by
  norm_num [izCanonicalCoefficient]

/-- The exact IZ-normalized scalar recurrence. It also holds at index zero,
although positive-index uniqueness below requires only indices at least one. -/
theorem izCanonicalCoefficient_recursion (n : ℕ) :
    izCanonicalCoefficient (n + 1) =
      ((25 * (n : ℝ) ^ 2 - 1) / 12) * izCanonicalCoefficient n +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 n,
          izCanonicalCoefficient j * izCanonicalCoefficient (n + 1 - j) := by
  have hrec : (zeroInstantonCoefficient (n + 1) : ℝ) =
      ((25 * (n : ℝ) ^ 2 - 1) / 48) * (zeroInstantonCoefficient n : ℝ) -
        (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 n,
          (zeroInstantonCoefficient j : ℝ) * (zeroInstantonCoefficient (n + 1 - j) : ℝ) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (zeroInstantonCoefficient_recursion n)
    push_cast at h
    exact h
  have hsum : (∑ j ∈ Finset.Icc 1 n,
      izCanonicalCoefficient j * izCanonicalCoefficient (n + 1 - j)) =
      (4 : ℝ) ^ (n + 1) * ∑ j ∈ Finset.Icc 1 n,
        (zeroInstantonCoefficient j : ℝ) * (zeroInstantonCoefficient (n + 1 - j) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have he : j + (n + 1 - j) = n + 1 := by
      have := Finset.mem_Icc.mp hj
      omega
    unfold izCanonicalCoefficient
    calc
      _ = ((4 : ℝ) ^ j * (4 : ℝ) ^ (n + 1 - j)) *
          ((zeroInstantonCoefficient j : ℝ) *
            (zeroInstantonCoefficient (n + 1 - j) : ℝ)) := by ring
      _ = _ := by rw [← pow_add, he]
  rw [hsum]
  unfold izCanonicalCoefficient
  rw [hrec, pow_succ]
  ring

/-- The genus-one value and positive-index recurrence determine every positive
coefficient. The value of `a 0` is unrestricted and never used. -/
theorem izCanonicalCoefficient_unique_positive (a : ℕ → ℝ) (h1 : a 1 = 1 / 12)
    (hr : ∀ n : ℕ, 1 ≤ n → a (n + 1) =
      ((25 * (n : ℝ) ^ 2 - 1) / 12) * a n +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 n, a j * a (n + 1 - j)) :
    ∀ g : ℕ, 1 ≤ g → a g = izCanonicalCoefficient g := by
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    intro hg
    by_cases hg1 : g = 1
    · simpa only [hg1, izCanonicalCoefficient_one] using h1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
    have hn : 1 ≤ n := by omega
    rw [hr n hn, izCanonicalCoefficient_recursion, ih n (by omega) hn]
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    rw [ih j (by omega) hj'.1, ih (n + 1 - j) (by omega) (by omega)]

/-- The same uniqueness result with the original project coefficient displayed
explicitly, for direct use in intersection-number identification. -/
theorem iz_recurrence_eq_zeroInstantonCoefficient (a : ℕ → ℝ) (h1 : a 1 = 1 / 12)
    (hr : ∀ n : ℕ, 1 ≤ n → a (n + 1) =
      ((25 * (n : ℝ) ^ 2 - 1) / 12) * a n +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 n, a j * a (n + 1 - j))
    (g : ℕ) (hg : 1 ≤ g) :
    a g = -(4 : ℝ) ^ g * (HigherOrder.zeroInstantonCoefficient g : ℝ) :=
  izCanonicalCoefficient_unique_positive a h1 hr g hg

end WP.Analysis
