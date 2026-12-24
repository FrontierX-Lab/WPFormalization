import Papers.WP.Proof.External.Classical.ActualOnePointNefFromSections
import Papers.WP.Proof.External.Classical.ActualMixedDegreeMinors

/-! A common nonzero scale within each triple suffices. No global sign is
chosen, and a terminal block of zero degrees is allowed. -/

noncomputable section
set_option autoImplicit false
namespace WP.NefFoundations

variable {K : Type} [Field K] {M : ℕ → ℝ} {d : ℕ}

theorem ScaledSectionCartierSlice.neighbors {k : ℕ} (h : ScaledSectionCartierSlice K M k) :
    0 ≤ M (k - 1) * M k ∧ 0 ≤ M k * M (k + 1) := by
  obtain ⟨T, q, hq, X, Y, Z, s, hs, h₁, h₂, h₃, _⟩ := h
  rw [X.degree_eq, Int.cast_natCast] at h₁
  rw [Y.degree_eq, Int.cast_natCast] at h₂
  rw [Z.degree_eq, Int.cast_natCast] at h₃
  constructor
  · apply nonneg_of_mul_nonneg_right _ (mul_self_pos.mpr hs)
    rw [mul_mul_mul_comm, ← h₁, ← h₂]
    positivity
  · apply nonneg_of_mul_nonneg_right _ (mul_self_pos.mpr hs)
    rw [mul_mul_mul_comm, ← h₂, ← h₃]
    positivity

private theorem same_sign (hs : ∀ k, k < d → 0 ≤ M k * M (k + 1))
    (hz : ∀ k, k < d → M k = 0 → M (k + 1) = 0)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ d) : 0 ≤ M i * M j := by
  induction j, hij using Nat.le_induction with
  | base => exact mul_self_nonneg _
  | succ j hij ih =>
    by_cases h : M j = 0
    · rw [hz j hj h, mul_zero]
    apply nonneg_of_mul_nonneg_left _ (mul_self_pos.mpr h)
    rw [show M i * M (j + 1) * (M j * M j) = M i * M j * (M j * M (j + 1)) by ring]
    exact mul_nonneg (ih (by omega)) (hs j hj)

theorem mixedMinors_of_sectionCuts
    (hc : ∀ k, 1 ≤ k → k < d → ScaledSectionCartierSlice K M k)
    (hz : ∀ k, k < d → M k = 0 → M (k + 1) = 0) : MixedMinors d M := by
  intro i j hij hj
  by_cases hd : d ≤ 1
  · rw [show i = j by omega, mul_comm]
  have hs (k : ℕ) (hk : k < d) : 0 ≤ M k * M (k + 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · exact (hc 1 le_rfl (by omega)).neighbors.1
    exact (hc k hp hk).neighbors.2
  induction j, hij using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ j hij ih =>
    by_cases h : M j = 0
    · have he := hz j (by omega) h
      rw [hz (j+1) hj he, he, mul_zero, mul_zero]
    have h₁ := (hc (j+1) (by omega) hj).teissier
    simp only [Nat.add_sub_cancel] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ (same_sign hs hz i j hij (by omega))
    have h₃ := mul_le_mul_of_nonneg_right (ih (by omega)) (hs j (by omega))
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero h)
    linarith only [h₂, h₃]

end WP.NefFoundations
