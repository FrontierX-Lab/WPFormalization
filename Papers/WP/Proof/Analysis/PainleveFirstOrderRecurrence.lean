import Papers.WP.Proof.External.Painleve
import Papers.WP.Proof.HigherOrder.PainleveFormalRecurrences

/-! Exact recurrence and Gamma normalization for the actual rational Painlevé
zero-instanton coefficients. No large-order conclusion is used in this module. -/
noncomputable section
namespace WP.Analysis
open WP.HigherOrder

/-- The rational-action rescaling of the actual canonical coefficients. -/
def painleveScaledCoefficient (g : ℕ) : ℝ :=
  -(192 / 25 : ℝ) ^ g * (zeroInstantonCoefficient g : ℝ)

/-- The positive real constant in the original Stokes normalization. -/
def painleveNormalizationScale : ℝ :=
  Real.pi / (External.stokesAmplitude * Real.sqrt External.painleveAction)

theorem painleve_action_pos : 0 < External.painleveAction := by
  unfold External.painleveAction
  positivity

theorem painleve_stokes_pos : 0 < External.stokesAmplitude := by
  unfold External.stokesAmplitude
  exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))

theorem painleve_normalization_pos : 0 < painleveNormalizationScale :=
  div_pos Real.pi_pos (mul_pos painleve_stokes_pos (Real.sqrt_pos.mpr painleve_action_pos))

theorem painleve_action_power (g : ℕ) :
    Real.rpow External.painleveAction (2 * (g : ℝ) - 1 / 2) =
      (192 / 25 : ℝ) ^ g / Real.sqrt External.painleveAction := by
  have hsq : External.painleveAction ^ 2 = (192 / 25 : ℝ) := by
    unfold External.painleveAction
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_sub painleve_action_pos,
    show 2 * (g : ℝ) = ((2 * g : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, pow_mul, hsq]
  congr 1
  norm_num [Real.sqrt_eq_rpow]

theorem normalizedZeroInstanton_eq_scaled (g : ℕ) :
    External.normalizedZeroInstanton g = painleveNormalizationScale *
      painleveScaledCoefficient g / Real.Gamma (2 * (g : ℝ) - 1 / 2) := by
  unfold External.normalizedZeroInstanton
  rw [painleve_action_power]
  unfold painleveNormalizationScale painleveScaledCoefficient
  ring

/-- Removing the two end terms of the actual convolution cancels the minus-one
part of the original linear coefficient exactly. -/
theorem zeroInstantonCoefficient_interior_recursion (n : ℕ) (hn : 2 ≤ n) :
    zeroInstantonCoefficient (n + 1) =
      (25 * (n : ℚ) ^ 2 / 48) * zeroInstantonCoefficient n -
        (1 / 2 : ℚ) * ∑ j ∈ Finset.Icc 2 (n - 1),
          zeroInstantonCoefficient j * zeroInstantonCoefficient (n + 1 - j) := by
  have h := zeroInstantonCoefficient_recursion n
  have hsplit : (∑ j ∈ Finset.Icc 1 n,
      zeroInstantonCoefficient j * zeroInstantonCoefficient (n + 1 - j)) =
      2 * zeroInstantonCoefficient 1 * zeroInstantonCoefficient n +
      ∑ j ∈ Finset.Icc 2 (n - 1),
        zeroInstantonCoefficient j * zeroInstantonCoefficient (n + 1 - j) := by
    have hset : Finset.Icc 1 n = insert 1 (insert n (Finset.Icc 2 (n - 1))) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega)]
    simp only [show n + 1 - 1 = n by omega, show n + 1 - n = 1 by omega]
    ring
  rw [hsplit, zeroInstantonCoefficient_one] at h
  linear_combination h

/-- Exact recurrence after multiplying by the rational action to genus order. -/
theorem painleveScaledCoefficient_recursion (n : ℕ) (hn : 2 ≤ n) :
    painleveScaledCoefficient (n + 1) = 4 * (n : ℝ) ^ 2 * painleveScaledCoefficient n +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 2 (n - 1),
        painleveScaledCoefficient j * painleveScaledCoefficient (n + 1 - j) := by
  have hrec : (zeroInstantonCoefficient (n + 1) : ℝ) =
      (25 * (n : ℝ) ^ 2 / 48) * (zeroInstantonCoefficient n : ℝ) -
      (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 2 (n - 1),
        (zeroInstantonCoefficient j : ℝ) * (zeroInstantonCoefficient (n + 1 - j) : ℝ) := by
    have h := congrArg (fun q : ℚ => (q : ℝ))
      (zeroInstantonCoefficient_interior_recursion n hn)
    push_cast at h
    exact h
  have hsum : (∑ j ∈ Finset.Icc 2 (n - 1),
      painleveScaledCoefficient j * painleveScaledCoefficient (n + 1 - j)) =
      (192 / 25 : ℝ) ^ (n + 1) * ∑ j ∈ Finset.Icc 2 (n - 1),
        (zeroInstantonCoefficient j : ℝ) * (zeroInstantonCoefficient (n + 1 - j) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have he : j + (n + 1 - j) = n + 1 := by obtain ⟨_, hj⟩ := Finset.mem_Icc.mp hj; omega
    unfold painleveScaledCoefficient
    calc
      _ = ((192 / 25 : ℝ) ^ j * (192 / 25 : ℝ) ^ (n + 1 - j)) *
          ((zeroInstantonCoefficient j : ℝ) *
           (zeroInstantonCoefficient (n + 1 - j) : ℝ)) := by ring
      _ = _ := by rw [← pow_add, he]
  rw [hsum]
  unfold painleveScaledCoefficient
  rw [hrec, pow_succ]
  ring

/-- The interior convolution contribution in the original Gamma normalization. -/
def painleveInteriorError (n : ℕ) : ℝ :=
  painleveNormalizationScale / (2 * Real.Gamma (2 * (n : ℝ) + 3 / 2)) *
    ∑ j ∈ Finset.Icc 2 (n - 1),
      painleveScaledCoefficient j * painleveScaledCoefficient (n + 1 - j)

theorem painleve_gamma_step (n : ℕ) (hn : 1 ≤ n) :
    Real.Gamma (2 * (n : ℝ) + 3 / 2) =
      ((16 * (n : ℝ)^2 - 1) / 4) * Real.Gamma (2 * (n : ℝ) - 1 / 2) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := Real.Gamma_add_one (show 2 * (n : ℝ) - 1 / 2 ≠ 0 by linarith)
  have h2 := Real.Gamma_add_one (show 2 * (n : ℝ) + 1 / 2 ≠ 0 by linarith)
  rw [show 2 * (n : ℝ) - 1 / 2 + 1 = 2 * (n : ℝ) + 1 / 2 by ring] at h1
  rw [show 2 * (n : ℝ) + 1 / 2 + 1 = 2 * (n : ℝ) + 3 / 2 by ring, h1] at h2
  rw [h2]
  ring

/-- The exact difference equation driving the first asymptotic correction. -/
theorem normalizedZeroInstanton_difference (n : ℕ) (hn : 2 ≤ n) :
    External.normalizedZeroInstanton (n + 1) - External.normalizedZeroInstanton n =
      External.normalizedZeroInstanton n / (16 * (n : ℝ)^2 - 1) +
        painleveInteriorError n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 16 * (n : ℝ)^2 - 1 ≠ 0 := by nlinarith [sq_nonneg ((n : ℝ) - 2)]
  have hg : Real.Gamma (2 * (n : ℝ) - 1 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  simp only [normalizedZeroInstanton_eq_scaled, Nat.cast_add, Nat.cast_one]
  rw [show 2 * ((n : ℝ) + 1) - 1 / 2 = 2 * (n : ℝ) + 3 / 2 by ring,
    painleveScaledCoefficient_recursion n hn]
  unfold painleveInteriorError
  rw [painleve_gamma_step n (by omega)]
  generalize he : 16 * (n : ℝ)^2 - 1 = d at hd ⊢
  generalize hGe : Real.Gamma (2 * (n : ℝ) - 1 / 2) = G at hg ⊢
  field_simp
  rw [← he]
  ring

end WP.Analysis
