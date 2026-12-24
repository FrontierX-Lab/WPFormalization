import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextWindowGrowth

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem window_floor {t m : ℕ} {u v w x : ℝ} (ht : m ≤ t + 1) (hd : 7 ≤ m + t)
    (hu : 0 < u) (hv : 0 ≤ v) (hx₁ : x ≤ 1) (hx : x * u ≤ v)
    (hx₀ : m = 0 → x = 0)
    (hg : 13 / 20 * (t : ℝ) * u + 3 / 5 * ((t : ℝ) - 1) * v ≤
      ((m : ℝ) + 1) * w) :
    let A := ((m : ℝ) + 1) * (2 * t + 7)
    let B := 2 * (t : ℝ) + 3 - 2 * m
    let K := A * w / u
    windowThreshold A B ≤ (B + 4) * (K + (1 - x) * K) := by
  let A := ((m : ℝ) + 1) * (2 * t + 7)
  let B := 2 * (t : ℝ) + 3 - 2 * m
  let K := A * w / u
  change windowThreshold A B ≤ (B + 4) * (K + (1 - x) * K)
  have ht' : 3 ≤ (t : ℝ) := by exact_mod_cast (show 3 ≤ t by omega)
  have hB : 0 < B := by
    have hm : (m : ℝ) ≤ t + 1 := by exact_mod_cast ht
    unfold B
    linarith
  let p := 13 / 20 * (t : ℝ) * (2 * t + 7)
  let q := 3 / 5 * ((t : ℝ) - 1) * (2 * t + 7)
  have hq : 0 ≤ q := by unfold q; exact mul_nonneg (by linarith) (by positivity)
  have hpq : q ≤ p := by unfold p q; nlinarith
  have hw : p * u + q * v ≤ K * u := by
    unfold K p q A
    rw [div_mul_cancel₀ _ hu.ne']
    linear_combination (2 * (t : ℝ) + 7) * hg
  have hp : p ≤ K := by
    apply (mul_le_mul_iff_left₀ hu).mp
    exact (le_add_of_nonneg_right (mul_nonneg hq hv)).trans hw
  by_cases hm : m = 0
  · subst m
    rw [hx₀ rfl]
    have h : windowThreshold A B ≤ (B + 4) * (p + (1 - 0) * p) := by
      have ht₀ : (7 : ℝ) ≤ t := by exact_mod_cast (by omega : 7 ≤ t)
      unfold windowThreshold A B p
      simp only [Nat.cast_zero]
      have h' : 0 ≤ 3 * (t : ℝ) / 10 - 3 / 2 := by linarith
      linear_combination (2 * (t : ℝ) + 7) ^ 2 * h'
    apply h.trans
    exact mul_le_mul_of_nonneg_left (add_le_add hp (by simpa using hp)) (by positivity)
  apply (window_threshold_le m t (by omega) ht hd).trans
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ B + 4 by positivity)
  have h₁ : p + x * q ≤ K := by
    apply (mul_le_mul_iff_left₀ hu).mp
    linear_combination hw + q * hx
  change _ ≤ K + (1 - x) * K
  have h₃ := hpq.trans hp
  unfold p q at h₁ h₃
  linear_combination h₁ + (1 - x) * h₃

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
