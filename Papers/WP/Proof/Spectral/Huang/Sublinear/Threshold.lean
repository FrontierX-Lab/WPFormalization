import Papers.WP.Proof.Spectral.Huang.UniformKernel.UniformKernelOrders

namespace WP.V5.Spectral
open WP.V5.Spectral.RawFollowup

/-- The polynomial genus threshold of Proposition S.8 implies the quadratic
threshold of the discarded-carrier estimates, for any supported grade. -/
theorem sublinear_grade_genus_budget (K C s ρ t : ℕ) (hC : 2 ≤ C) (hKC : K ≤ C)
    (hs : 1 ≤ s) (hρ : 1 ≤ ρ) (ht : t ≤ ρ) :
    K * (s + t ^ 2) ≤ (C * ρ) ^ C * s := by
  have hρ₂ : 1 ≤ ρ ^ 2 := by simpa using Nat.pow_le_pow_left hρ 2
  have hgrade : t ^ 2 ≤ ρ ^ 2 := Nat.pow_le_pow_left ht 2
  have hsum : s + t ^ 2 ≤ 2 * (ρ ^ 2 * s) := by
    have h₁ : s ≤ ρ ^ 2 * s := by simpa using Nat.mul_le_mul_right s hρ₂
    have h₂ : t ^ 2 ≤ ρ ^ 2 * s := hgrade.trans (by
      simpa using Nat.mul_le_mul_left (ρ ^ 2) hs)
    omega
  have hK : 2 * K ≤ C ^ 2 := calc
    _ ≤ 2 * C := Nat.mul_le_mul_left 2 hKC
    _ ≤ C * C := Nat.mul_le_mul_right C hC
    _ = _ := (pow_two C).symm
  have hpow : (C * ρ) ^ 2 ≤ (C * ρ) ^ C := by
    exact Nat.pow_le_pow_right (by positivity) hC
  calc
    _ ≤ K * (2 * (ρ ^ 2 * s)) := Nat.mul_le_mul_left K hsum
    _ = (2 * K) * ρ ^ 2 * s := by ring
    _ ≤ C ^ 2 * ρ ^ 2 * s := Nat.mul_le_mul_right s (Nat.mul_le_mul_right _ hK)
    _ = (C * ρ) ^ 2 * s := by ring
    _ ≤ _ := Nat.mul_le_mul_right s hpow

/-- The same threshold gives the retained reconstruction range and excludes
whole-surface carriers below the test support. -/
theorem sublinear_retained_domain (C g n R : ℕ) (T : ℝ) (hC : 2 ≤ C)
    (hdom : ((C * huangOrder R T : ℕ) : ℝ) ^ C * (n + 1 : ℝ) ≤ g) :
    3 ≤ g ∧ 2 * R < ambientFactorialIndex g n ∧
      T < Real.pi * ((g : ℝ) - 1 + (n : ℝ) / 2) := by
  let ρ := huangOrder R T
  have hρ : 1 ≤ ρ := RetainedProof.huang_order_pos R T
  have hR : R + 1 ≤ ρ := RetainedProof.huang_order_ge R T
  have hdomNat : (C * ρ) ^ C * (n + 1) ≤ g := by
    exact_mod_cast hdom
  have hsmall : 2 * ρ + 2 ≤ g := by
    have hpow : (C * ρ) ^ 2 ≤ (C * ρ) ^ C := Nat.pow_le_pow_right (by positivity) hC
    calc
      _ ≤ (2 * ρ) ^ 2 := by nlinarith
      _ ≤ (C * ρ) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right ρ hC) 2
      _ ≤ (C * ρ) ^ C := hpow
      _ ≤ (C * ρ) ^ C * (n + 1) := by
        simpa using Nat.mul_le_mul_left ((C * ρ) ^ C) (show 1 ≤ n + 1 by omega)
      _ ≤ _ := hdomNat
  refine ⟨by omega, by unfold ambientFactorialIndex; omega, ?_⟩
  have hT : T ≤ ρ := (Nat.le_ceil T).trans (by
    exact_mod_cast (show ⌈T⌉₊ ≤ ρ by dsimp [ρ, huangOrder]; omega))
  have hρg : (ρ : ℝ) + 1 < g := by exact_mod_cast (show ρ + 1 < g by omega)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hming : T < (g : ℝ) - 1 + (n : ℝ) / 2 := by linarith
  have hnonneg : 0 ≤ (g : ℝ) - 1 + (n : ℝ) / 2 := by
    have : (3 : ℝ) ≤ g := by exact_mod_cast (show 3 ≤ g by omega)
    linarith
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  apply hming.trans_le
  simpa using mul_le_mul_of_nonneg_right hpi hnonneg

end WP.V5.Spectral
