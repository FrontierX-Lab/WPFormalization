import Papers.WP.Proof.Analysis.GammaBinetPartialFraction
import Papers.WP.Proof.Analysis.GammaBinetMoments
import Papers.WP.Proof.Analysis.GammaBinetGeometric

noncomputable section
namespace WP.Analysis
open Real

private theorem hasSum_binetPole_coefficient (t : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => 2 * (-1 : ℝ) ^ k * t ^ (2 * k) /
      (2 * Real.pi * ((n : ℝ) + 1)) ^ (2 * k + 2))
      ((bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * t ^ (2 * k)) := by
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1 + 1) = 1 := by
    rw [← pow_add, show k + (k + 1 + 1) = 2 * (k + 1) by omega, pow_mul]
    norm_num
  have hs := (hasSum_binetPole_moment (k + 1) (by omega)).mul_left
    ((-1 : ℝ) ^ k * t ^ (2 * k))
  convert hs using 1
  · funext n
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]
    ring
  · calc
      _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1 + 1)) *
          ((bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * t ^ (2 * k)) := by
        rw [hsign, one_mul]
      _ = _ := by ring

/-- The sharp first-omitted-term estimate for the Binet kernel, with the
polynomial indexed from zero. -/
theorem abs_gammaBinetKernel_sub_sum_range_le (t : ℝ) (ht : 0 < t) (m : ℕ) :
    |gammaBinetKernel t - ∑ k ∈ Finset.range m,
      (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * t ^ (2 * k)| ≤
      |(bernoulli (2 * (m + 1)) : ℝ)| / ((2 * (m + 1)).factorial : ℝ) * t ^ (2 * m) := by
  let a (n : ℕ) : ℝ := 2 * Real.pi * ((n : ℝ) + 1)
  let r (n : ℕ) : ℝ := 2 / (t ^ 2 + a n ^ 2) -
    ∑ k ∈ Finset.range m, 2 * (-1 : ℝ) ^ k * t ^ (2 * k) / a n ^ (2 * k + 2)
  have hr : HasSum r (gammaBinetKernel t - ∑ k ∈ Finset.range m,
      (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * t ^ (2 * k)) :=
    (hasSum_gammaBinetKernel t ht).sub
      (hasSum_sum (fun k _ => hasSum_binetPole_coefficient t k))
  have hb : HasSum (fun n : ℕ => 2 * t ^ (2 * m) / a n ^ (2 * m + 2))
      (|(bernoulli (2 * (m + 1)) : ℝ)| / ((2 * (m + 1)).factorial : ℝ) * t ^ (2 * m)) := by
    convert (hasSum_binetPole_moment_abs (m + 1) (by omega)).mul_left (t ^ (2 * m)) using 1
    · funext n
      dsimp [a]
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]
      ring
    · ring
  have hbound (n : ℕ) : |r n| ≤ 2 * t ^ (2 * m) / a n ^ (2 * m + 2) := by
    exact abs_binet_fraction_geometric_remainder_le t (a n) ht.le (by dsimp [a]; positivity) m
  have hn : Summable (fun n => |r n|) := by simpa only [Real.norm_eq_abs] using hr.summable.norm
  calc
    _ = |∑' n : ℕ, r n| := by rw [hr.tsum_eq]
    _ ≤ ∑' n : ℕ, |r n| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hr.summable.norm
    _ ≤ ∑' n : ℕ, 2 * t ^ (2 * m) / a n ^ (2 * m + 2) :=
      Summable.tsum_le_tsum hbound hn hb.summable
    _ = _ := hb.tsum_eq

/-- The first-omitted Bernoulli term bounds the Binet kernel remainder for
all positive real arguments and every truncation order `K ≥ 1`. -/
theorem abs_gammaBinetKernel_sub_sum_Icc_le (K : ℕ) (hK : 1 ≤ K)
    (t : ℝ) (ht : 0 < t) :
    |gammaBinetKernel t - ∑ k ∈ Finset.Icc 1 (K - 1),
      (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) * t ^ (2 * k - 2)| ≤
      |(bernoulli (2 * K) : ℝ)| / ((2 * K).factorial : ℝ) * t ^ (2 * K - 2) := by
  have hsum : (∑ k ∈ Finset.Icc 1 (K - 1),
      (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) * t ^ (2 * k - 2)) =
      ∑ k ∈ Finset.range (K - 1),
        (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) * t ^ (2 * k) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro k _
    rw [show 1 + k = k + 1 by omega, show 2 * (k + 1) - 2 = 2 * k by omega]
  rw [hsum]
  have h := abs_gammaBinetKernel_sub_sum_range_le t ht (K - 1)
  rwa [Nat.sub_add_cancel hK, show 2 * (K - 1) = 2 * K - 2 by omega] at h

end WP.Analysis
