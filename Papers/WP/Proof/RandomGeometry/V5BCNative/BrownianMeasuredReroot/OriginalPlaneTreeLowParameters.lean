import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTiltWindow
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkEnergy

/-! Constants for passing from integer heights on the fourth-power size window
to spatial scale 1/L and time scale 1/L^4. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
open Mark

def factor : ℝ := 1 + 1 / 29282

theorem factor_gt : 1 < factor := by norm_num [factor]

theorem factor_le {k : ℕ} (hk : 0 < k) (J : ℕ) :
    factor ^ J ≤ weight (3 * (3 * k)) ^ (J * k ^ 4) := by
  rw [Nat.mul_comm J, pow_mul]
  have h₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  apply pow_le_pow_left₀ (zero_le_one.trans factor_gt.le)
  unfold factor weight
  refine le_trans ?_ (one_add_mul_le_pow (by linarith [show 0 <
    1 / (2 * (((3 * (3 * k) : ℕ) : ℝ) + 2) ^ 4) by positivity]) (k ^ 4))
  push_cast
  rw [← mul_div_assoc, mul_one]
  apply add_le_add_right
  apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
  have h := pow_le_pow_left₀ (show 0 ≤ 3 * (3 * (k : ℝ)) + 2 by positivity)
    (show 3 * (3 * (k : ℝ)) + 2 ≤ 11 * k by linarith) 4
  linarith only [h]

theorem radius_ok {L k n : ℕ} (hL : 0 < L) (hk : 0 < k) (hn : n ∈ window (L * k)) :
    1 / (2 * (L : ℝ)) + 2 * scale n ≤ scale n * ((3 * k : ℕ) : ℝ) := by
  let K : ℝ := L * (k : ℝ)
  have hK : 0 < K := by unfold K; positivity
  have h₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have h₂ : (2 * n + 1 : ℕ) ≤ 4 * (L * k) ^ 4 := by
    have h := (Finset.mem_Ico.mp hn).2
    omega
  have hs : Real.sqrt ((2 * n + 1 : ℕ) : ℝ) ≤ 2 * K ^ 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [show (2 * K ^ 2) ^ 2 = 4 * ((L : ℝ) * k) ^ 4 by unfold K; ring]
    exact_mod_cast h₂
  have hs' : 1 / (2 * K) ≤ scale n := by
    apply le_of_sq_le_sq _ (scale_pos n).le
    rw [scale_sq, OddBridge.ratio, ← div_eq_mul_inv, div_pow, one_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hs, sq_nonneg K]
  have h₃ : 1 / (2 * (L : ℝ)) ≤ scale n * k := by
    calc
      _ = 1 / (2 * K) * k := by unfold K; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hs' (by positivity)
  push_cast
  linarith only [h₃, mul_le_mul_of_nonneg_left h₁ (scale_pos n).le]

theorem level_ok {L k n : ℕ} (hL : 0 < L) (hn : n ∈ window (L * k)) (J : ℕ) :
    ((J * k ^ 4 : ℕ) : ℝ) ≤ (J : ℝ) / L ^ 4 * n := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h : ((L : ℝ) * k) ^ 4 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
  push_cast
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg J))

theorem cost_ok (L k : ℕ) :
    12 * ((L * k : ℕ) : ℝ) ^ 2 *
      (4 / ((((3 * k : ℕ) : ℝ) + 2) * (((3 * k : ℕ) : ℝ) + 1))) ≤ 48 * (L : ℝ) ^ 2 := by
  push_cast
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply sub_nonneg.mp
  ring_nf
  positivity

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
