import Papers.WP.Proof.External.Classical.ActualOnePointNefOfCartierSlices

/-! Propagate adjacent degree inequalities through positive linear
combinations of two divisor classes. The end entries need not be positive. -/

noncomputable section
set_option autoImplicit false
namespace WP.NefFoundations

def MixedMinors (d : ℕ) (M : ℕ → ℝ) : Prop :=
  ∀ i j, i ≤ j → j < d → M i * M (j + 1) ≤ M (i + 1) * M j

theorem mixedMinors_of_adjacent {d : ℕ} {M : ℕ → ℝ}
    (h : ∀ k, 1 ≤ k → k < d → 0 ≤ M (k - 1) ∧ 0 < M k ∧ M (k - 1) * M (k + 1) ≤ M k ^ 2) :
    MixedMinors d M := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => intro _; exact le_of_eq (mul_comm _ _)
  | succ j hij ih =>
    intro hd
    obtain ⟨_, hj, he⟩ := h (j + 1) (by omega) hd
    obtain ⟨hi, _, _⟩ := h (i + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at he hi
    by_cases h₀ : i = j
    · subst j
      rwa [← sq]
    have hj' := (h j (by omega) (by omega)).2.1
    apply le_of_mul_le_mul_right _ hj'
    calc
      _ = M i * (M j * M (j + 1 + 1)) := by ring
      _ ≤ M i * M (j + 1) ^ 2 := mul_le_mul_of_nonneg_left he hi
      _ = M i * M (j + 1) * M (j + 1) := by ring
      _ ≤ M (i + 1) * M j * M (j + 1) :=
        mul_le_mul_of_nonneg_right (ih (by omega)) hj.le
      _ = _ := by ring

theorem MixedMinors.combine {d : ℕ} {M : ℕ → ℝ} (h : MixedMinors (d + 1) M)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    MixedMinors d (fun i => u * M i + v * M (i + 1)) := by
  intro i j hij hd
  rcases hij.eq_or_lt with rfl | hij
  · exact le_of_eq (mul_comm _ _)
  dsimp only
  have h₀ := mul_le_mul_of_nonneg_left (h i j hij.le (by omega)) (sq_nonneg u)
  have h₁ := mul_le_mul_of_nonneg_left (h i (j+1) (by omega) (by omega)) (mul_nonneg hu hv)
  have h₂ := mul_le_mul_of_nonneg_left (h (i+1) j hij (by omega)) (mul_nonneg hu hv)
  have h₃ := mul_le_mul_of_nonneg_left (h (i+1) (j+1) (by omega) (by omega)) (sq_nonneg v)
  linarith only [h₀, h₁, h₂, h₃]

end WP.NefFoundations
