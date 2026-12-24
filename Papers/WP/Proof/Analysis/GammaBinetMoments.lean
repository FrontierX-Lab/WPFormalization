import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

noncomputable section
namespace WP.Analysis
open Real Filter

/-- Signed Bernoulli value of each even moment of the Binet poles. -/
theorem hasSum_binetPole_moment (k : ℕ) (hk : 1 ≤ k) :
    HasSum (fun n : ℕ => 2 / (2 * Real.pi * ((n : ℝ) + 1)) ^ (2 * k))
      ((-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) := by
  have hζ := hasSum_zeta_nat (by omega : k ≠ 0)
  have hshift : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (2 * k))
      ((-1 : ℝ) ^ (k + 1) * 2 ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) := by
    have hs := (hasSum_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ (2 * k)) 1).mpr
      (by simpa [Finset.sum_range_one, show 2 * k ≠ 0 by omega] using hζ)
    simpa only [Nat.cast_add, Nat.cast_one] using hs
  have h2pow : (2 : ℝ) ^ (2 * k - 1) * 2 = 2 ^ (2 * k) := by
    rw [← pow_succ]
    congr 1
    omega
  convert hshift.mul_left (2 / (2 * Real.pi) ^ (2 * k)) using 1
  · funext n
    rw [mul_pow]
    ring
  · rw [mul_pow, ← h2pow]
    field_simp

/-- Absolute Bernoulli value of each even moment, using positivity of the
summands to recover the sign without assuming it separately. -/
theorem hasSum_binetPole_moment_abs (k : ℕ) (hk : 1 ≤ k) :
    HasSum (fun n : ℕ => 2 / (2 * Real.pi * ((n : ℝ) + 1)) ^ (2 * k))
      (|(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ)) := by
  have h := hasSum_binetPole_moment k hk
  have hnonneg := h.nonneg (fun n => by positivity)
  have hid : (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) =
      |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) := by
    rw [← abs_of_nonneg hnonneg, abs_div, abs_mul, abs_pow]
    norm_num
  rwa [hid] at h

end WP.Analysis
