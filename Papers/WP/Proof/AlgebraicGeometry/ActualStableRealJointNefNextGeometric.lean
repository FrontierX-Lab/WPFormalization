import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFiniteWeight

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis WP.Analysis.PositiveProduct

/-- Every two-by-two minor of the lower triangular Toeplitz kernel is nonnegative. -/
def ToeplitzPositive (u : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ j → ∀ n : ℕ, u i * u (j + n) ≤ u (i + n) * u j

theorem geometric_preserves_toeplitz {u v : ℕ → ℝ} {t : ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (ht : 0 ≤ t)
    (h₀ : v 0 = u 0) (hr : ∀ i, v (i + 1) = u (i + 1) + t * v i)
    (h : ToeplitzPositive u) : ToeplitzPositive v := by
  have hx (i j : ℕ) (hij : i ≤ j) (n : ℕ) :
      v i * u (j + n) ≤ u (i + n) * v j := by
    induction i generalizing j n with
    | zero =>
      rw [h₀]
      apply (h 0 j hij n).trans
      apply mul_le_mul_of_nonneg_left _ (hu _)
      cases j with
      | zero => rw [h₀]
      | succ j => rw [hr]; exact le_add_of_nonneg_right (mul_nonneg ht (hv _))
    | succ i ih =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      rw [hr, hr j]
      have hp := ih j (by omega) (n + 1)
      rw [show j + (n + 1) = j + 1 + n by omega,
        show i + (n + 1) = i + 1 + n by omega] at hp
      linarith only [h (i + 1) (j + 1) hij n, mul_le_mul_of_nonneg_left hp ht]
  intro i j hij n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, hr, hr]
    have hh := hx i j hij (n + 1)
    rw [← Nat.add_assoc, ← Nat.add_assoc] at hh
    linarith only [hh, mul_le_mul_of_nonneg_left ih ht]

theorem finite_inverse_toeplitz (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (s : Finset ℕ) :
    ToeplitzPositive (WP.realCoeff (finiteInverse a s)) := by
  induction s using Finset.induction_on with
  | empty =>
    intro i j hij n
    by_cases h : j + n = 0
    · rw [show n = 0 by omega]
      simp
    have he : finiteInverse a ∅ = fun _ => 1 := by funext z; simp [finiteInverse]
    have hz : WP.realCoeff (finiteInverse a ∅) (j + n) = 0 := by
      rw [he]
      simp [WP.realCoeff, ← taylor_coeff, taylor_const, show ¬(j = 0 ∧ n = 0) by omega]
    rw [hz, mul_zero]
    exact mul_nonneg ((finiteInverse_nonnegative a ha _).2.2 _)
      ((finiteInverse_nonnegative a ha _).2.2 _)
  | @insert i s hi ih =>
    refine geometric_preserves_toeplitz (finiteInverse_nonnegative a ha s).2.2
      (finiteInverse_nonnegative a ha _).2.2 (inv_nonneg.mpr (ha i).le)
      ?_ (finite_weight_rec a ha i s hi) ih
    simp [WP.realCoeff, WP.coeff, finiteInverse, inverseFactor, factor_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
