import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformPlaneLabelledTrees

/-! A uniform lower bound on the mass of a size window for critical labelled
trees. The estimate follows from the central binomial recurrence. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

private theorem binom_lower {n : ℕ} (hn : 0 < n) :
    (4 : ℝ) ^ n ≤ 2 * Real.sqrt n * n.centralBinom := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [show Nat.centralBinom 1 = 2 by decide]
  | succ n hn ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have hc : ((n : ℝ) + 1) * (n + 1).centralBinom =
        2 * (2 * (n : ℝ) + 1) * n.centralBinom := by exact_mod_cast h
    have hs : 2 * Real.sqrt n * ((n : ℝ) + 1) ≤
        Real.sqrt ((n : ℝ) + 1) * (2 * n + 1) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      apply sub_nonneg.mp
      ring_nf
      positivity
    rw [pow_succ, Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) + 1 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n.centralBinom),
      congrArg (fun y => Real.sqrt ((n : ℝ) + 1) * y) hc,
      mul_le_mul_of_nonneg_left ih (show 0 ≤ (n : ℝ) + 1 by positivity)]

def sizeMass (n : ℕ) := (Fintype.card (PlaneLabelledTree n) : ℝ) / 12 ^ n

theorem sizeMass_lower {n : ℕ} (hn : 0 < n) :
    1 ≤ 2 * Real.sqrt n * ((n : ℝ) + 1) * sizeMass n := by
  rw [sizeMass, planeLabelledTree_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    show (12 : ℝ) = 4 * 3 by norm_num, mul_pow]
  have hc : ((n : ℝ) + 1) * catalan n = n.centralBinom :=
    by exact_mod_cast succ_mul_catalan_eq_centralBinom n
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  calc
    _ ≤ 2 * Real.sqrt n * n.centralBinom * 3 ^ n :=
      mul_le_mul_of_nonneg_right (binom_lower hn) (by positivity)
    _ = _ := by rw [← hc]; ring

def window (K : ℕ) := Finset.Ico (K ^ 4) (2 * K ^ 4)

theorem sizeMass_window {K : ℕ} (hK : 0 < K) :
    1 ≤ 12 * (K : ℝ) ^ 2 * ∑ n ∈ window K, sizeMass n := by
  have h (n : ℕ) (hn : n ∈ window K) :
      1 ≤ (K : ℝ) ^ 4 * (12 * (K : ℝ) ^ 2 * sizeMass n) := by
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hn
    have h₁ : (n : ℝ) + 1 ≤ 2 * (K : ℝ) ^ 4 := by exact_mod_cast hu
    have h₂ : Real.sqrt n ≤ 2 * (K : ℝ) ^ 2 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [show 0 ≤ (K : ℝ) ^ 4 by positivity]⟩
    have hm : 0 ≤ sizeMass n := by unfold sizeMass; positivity
    calc
      1 ≤ _ := sizeMass_lower ((show 0 < K ^ 4 by positivity).trans_le hl)
      _ ≤ 2 * (2 * (K : ℝ) ^ 2) * (2 * (K : ℝ) ^ 4) * sizeMass n := by gcongr
      _ = (K : ℝ) ^ 4 * (8 * (K : ℝ) ^ 2 * sizeMass n) := by ring
      _ ≤ _ := by gcongr; norm_num
  have hw : (window K).card = K ^ 4 := by rw [window, Nat.card_Ico]; omega
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_const, hw, nsmul_eq_mul, Nat.cast_pow, mul_one, ← Finset.mul_sum,
    ← Finset.mul_sum] at hs
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact hs) (show 0 < (K : ℝ) ^ 4 by positivity)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
