import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWidthBound

/-! Choose a single integer separating the label and crossing scales.
The estimates here apply uniformly in the smaller scale R. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def height (K R : ℕ) := 320 * K * R

def cutoff (K R : ℕ) := 10000 * height K R ^ 2

def threshold (K R : ℕ) := K ^ 2 * R ^ 4

private theorem unit_gain {R : ℕ} (hR : 0 < R) :
    1 + 1 / (10 : ℝ) ^ 8 ≤ weight (60 * R) ^ (R ^ 4) := by
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hr' : (0 : ℝ) < R := by exact_mod_cast hR
  have h : 2 * ((60 * (R : ℝ) + 2) ^ 4) ≤ 10 ^ 8 * (R : ℝ) ^ 4 := by
    calc
      _ ≤ 2 * ((62 * (R : ℝ)) ^ 4) := by gcongr; linarith
      _ = 2 * 62 ^ 4 * (R : ℝ) ^ 4 := by ring
      _ ≤ _ := by gcongr; norm_num
  unfold weight
  push_cast
  have ht : (-2 : ℝ) ≤ 1 / (2 * (60 * R + 2 : ℝ) ^ 4) :=
    le_trans (by norm_num : (-2 : ℝ) ≤ 0) (by positivity)
  refine le_trans ?_ (one_add_mul_le_pow ht (R ^ 4))
  apply add_le_add_right
  rw [Nat.cast_pow]
  field_simp
  linarith only [h]

theorem gain_large {K R : ℕ} (hK : 10 ^ 100 ≤ K) (hR : 0 < R) :
    10 ^ 40 * (K : ℝ) ^ 4 ≤ weight (60 * R) ^ threshold K R - 1 := by
  let a := 1 + 1 / (10 : ℝ) ^ 8
  have hk : (10 : ℝ) ^ 100 ≤ K := by exact_mod_cast hK
  have hk' : 1 ≤ (K : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hk])
  have ha : 1 ≤ a := by unfold a; norm_num
  have hb : (K : ℝ) / 10 ^ 8 ≤ a ^ K := by
    refine le_trans ?_ (one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 10 ^ 8 by norm_num) K)
    linarith
  rw [le_sub_iff_add_le, threshold, mul_comm (K ^ 2), pow_mul]
  calc
    _ ≤ ((K : ℝ) / 10 ^ 8) ^ 5 := by
      linarith only [hk', mul_le_mul_of_nonneg_right hk (pow_nonneg (Nat.cast_nonneg K) 4)]
    _ ≤ (a ^ K) ^ 5 := pow_le_pow_left₀ (by positivity) hb 5
    _ ≤ a ^ (K ^ 2) := by
      rw [← pow_mul, sq]
      exact pow_le_pow_right₀ ha (Nat.mul_le_mul_left _ (by omega))
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (unit_gain hR) _

theorem huge_small {K R : ℕ} (hK : 10 ^ 100 ≤ K) (hR : 0 < R)
    (F : Finset Forest) (hF : ∀ t ∈ F,
      t.numNodes ≤ cutoff K R ^ 2 ∧ huge R (threshold K R) t) :
    (∑ t ∈ F, treeWeight t) ≤ 1 / (2000 * (height K R : ℝ) ^ 2) := by
  have hk : 0 < K := by omega
  have hh : 0 < height K R := by unfold height; positivity
  have hs := huge_cost hR _ _ F hF
  have hpos : (0 : ℝ) < 10 ^ 40 * (K : ℝ) ^ 4 * (threshold K R : ℝ) := by
    unfold threshold
    positivity
  refine le_of_mul_le_mul_left ?_ hpos
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (gain_large hK hR) (Nat.cast_nonneg (threshold K R)))
    (Finset.sum_nonneg fun _ _ => (treeWeight_pos _).le)) (hs.trans ?_)
  unfold threshold cutoff height
  push_cast
  have h₁ : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have h₂ : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hp := mul_le_mul (one_le_pow₀ h₁ (n := 4)) (one_le_pow₀ h₂ (n := 4))
    zero_le_one (by positivity)
  field_simp
  nlinarith [show 0 ≤ (K : ℝ) ^ 4 * R ^ 3 by positivity,
    show 0 ≤ (K : ℝ) ^ 4 * R ^ 2 by positivity]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
