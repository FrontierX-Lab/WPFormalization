import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselAbsolute

/-! Uniform two-sided control of the renewal sequence and exact tail convolution. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

open WP.Analysis

theorem prelim (n : ℕ) : 0.29 ≤ cf n A ∧ cf n A ≤ 2.04 := by
  let f (i : ℕ) := u i * theta 0 (n - i)
  have hc : (0 : ℝ) ∈ Set.Icc 0 y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hf (i) : 0 ≤ f i :=
    mul_nonneg (u_nonneg _) (by linarith [piTheta_ge_one 0 hc (n - i)])
  have hm (i) : f (i + 1) ≤ f i := by
    exact mul_le_mul (u_le i) (theta_monotone_of_weight_nonneg 0 (weight_nonneg 0 hc)
      (by omega : n - (i + 1) ≤ n - i))
      (by linarith [piTheta_ge_one 0 hc (n - (i + 1))]) (u_nonneg _)
  have he : cf n A = f 0 - ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * f (1 + j) := by
    rw [A, cf_mul, Finset.sum_range_succ']
    simp only [K_inv_theta, K_sign, f, pow_succ, add_comm 1, pow_zero, one_mul]
    rw [sub_eq_neg_add, ← Finset.sum_neg_distrib]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
    ring
  have h₀ : f 0 = theta 0 n := by simp [f,u_zero]
  have h₁ : f 1 ≤ 0.705 * theta 0 n :=
    mul_le_mul u_one (theta_monotone_of_weight_nonneg 0 (weight_nonneg 0 hc) (Nat.sub_le n 1))
      (by linarith [piTheta_ge_one 0 hc (n - 1)]) (by norm_num)
  obtain ⟨hl,hu⟩ := alternating_range f hf hm n 1
  constructor
  · linarith [piTheta_ge_one 0 hc n]
  linarith [theta_bound n]

def tail (n : ℕ) := 1 - psum D n

theorem tail_zero : tail 0 = 1 := by
  have hd : cf 0 D = 0 := d_zero
  simp [tail, psum, hd]

theorem tail_le (n : ℕ) : tail n ≤ 1 :=
  sub_le_self _ (psum_nonneg (U := D) d_nonneg _)

theorem tail_mono : Antitone tail := fun _ _ h =>
  sub_le_sub_left (psum_mono (U := D) d_nonneg h) _

theorem tail_conv (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), tail j * cf (n - j) A) = 1 := by
  have ht (j : ℕ) : cf j ((1 - D) * geom) = tail j := by
    rw [sub_mul, one_mul, map_sub, ← psum_eq, tail]
    simp [geom]
  have he := congrArg (cf n) (show (1 - D) * geom * A = geom by
    rw [mul_comm _ A, ← mul_assoc, A_D, one_mul])
  rw [cf_mul] at he
  simp_rw [ht] at he
  exact he.trans (coeff_mk _ _)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
