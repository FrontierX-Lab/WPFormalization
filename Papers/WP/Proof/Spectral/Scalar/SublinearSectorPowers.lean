import Mathlib

/-! The saddle-power comparisons in the two Appendix S deficit sectors. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.CriticalMovingNumerics

/-- The first scalar comparison of (S.11), also when there are no forced
cusps and the saddle power is negative. -/
theorem sublinear_saddle_power_bound (n g x : ℝ) (B Δ d : ℕ)
    (hn : 0 < n) (hg : 0 < g) (hx : 0 < x)
    (hxlo : n / (16 * g) ≤ x) (hxhi : x ≤ n / g) (hindex : Δ + B = d + 1) :
    n * x ^ ((B : ℤ) - 1) * g ^ (-(Δ : ℤ)) ≤ 16 * (n ^ B / g ^ d) := by
  have hgInv : 0 ≤ (g ^ Δ)⁻¹ := inv_nonneg.mpr (pow_nonneg hg.le _)
  rw [zpow_neg, zpow_natCast]
  cases B with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, zpow_neg_one, pow_zero]
    have hmul : n ≤ x * (16 * g) := (div_le_iff₀ (by positivity)).mp hxlo
    have hInv : x⁻¹ ≤ (16 * g) / n := by
      apply (le_div_iff₀ hn).2
      calc
        _ = n * x⁻¹ := mul_comm _ _
        _ ≤ (x * (16 * g)) * x⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hx.le)
        _ = _ := by field_simp
    calc
      _ ≤ n * ((16 * g) / n) * (g ^ Δ)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInv hn.le) hgInv
      _ = _ := by
        have hΔ : Δ = d + 1 := by omega
        rw [hΔ, pow_succ]
        field_simp
  | succ k =>
    have hExp : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; omega
    rw [hExp, zpow_natCast]
    have hindex' : k + Δ = d := by omega
    calc
      _ ≤ n * (n / g) ^ k * (g ^ Δ)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxhi _) hn.le) hgInv
      _ = n ^ (k + 1) / g ^ d := by
        rw [div_pow, ← hindex', pow_add g, pow_succ n k]
        field_simp [ne_of_gt hg]
      _ ≤ 16 * (n ^ (k + 1) / g ^ d) :=
        le_mul_of_one_le_left (by positivity) (by norm_num)

/-- The full-sector comparison in (S.11) preserves the original genus and
cusp exponents under (dge r). -/
theorem sublinear_large_base_deficit_power (n g : ℝ) (B d r : ℕ)
    (hn : 1 ≤ n) (hng : n ≤ g) (hB : B ≤ d + 1) (hdr : r ≤ d) :
    n ^ B / g ^ d ≤ n ^ (r + 1) / g ^ r := by
  have hn0 : 0 ≤ n := by linarith
  have hg : 0 < g := by linarith
  have hnum : n ^ B ≤ n ^ (d + 1) := pow_le_pow_right₀ hn hB
  have hrat : n ^ (d - r) / g ^ (d - r) ≤ 1 :=
    (div_le_one (pow_pos hg _)).mpr (pow_le_pow_left₀ hn0 hng _)
  calc
    _ ≤ n ^ (d + 1) / g ^ d := div_le_div_of_nonneg_right hnum (by positivity)
    _ = (n ^ (r + 1) / g ^ r) * (n ^ (d - r) / g ^ (d - r)) := by
      have hnexp : d + 1 = (r + 1) + (d - r) := by omega
      calc
        _ = (n ^ (r + 1) * n ^ (d - r)) / (g ^ r * g ^ (d - r)) := by
          rw [← pow_add n, ← pow_add g, ← hnexp, Nat.add_sub_of_le hdr]
        _ = _ := by ring
    _ ≤ _ := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hrat (by positivity : 0 ≤ n ^ (r + 1) / g ^ r)

/-- The two small-base sectors of (S.11) use the same arithmetic identity.
The high sector uses the cutoff (q) only in the factorial ratio, and the
low sector spends the remaining (q-j) in the outer cusp power. -/
theorem sublinear_small_base_deficit_powers (n g x : ℝ) (B Δ d q j : ℕ)
    (hn : 1 ≤ n) (hng : n ≤ g) (hx : 0 < x)
    (hxlo : n / (16 * g) ≤ x) (hxhi : x ≤ n / g)
    (hindex : Δ + B = d + 1) (_hB : B ≤ d + 1) (hj : j ≤ q) :
    n * x ^ ((B : ℤ) - 1) * g ^ (-(Δ : ℤ) - (q : ℤ)) ≤
        16 * (n ^ (d + q + 1) / g ^ (d + q)) ∧
    n * x ^ ((B : ℤ) - 1 + (q : ℤ) - (j : ℤ)) * g ^ (-(Δ : ℤ) - (j : ℤ)) ≤
        16 * (n ^ (d + q + 1) / g ^ (d + q)) := by
  have hn0 : 0 < n := by linarith
  have hg : 0 < g := by linarith
  constructor
  · have h := sublinear_saddle_power_bound n g x B (Δ + q) (d + q)
      hn0 hg hx hxlo hxhi (by omega)
    have h' := sublinear_large_base_deficit_power n g B (d + q) (d + q)
      hn hng (by omega) le_rfl
    have hexp : (-((Δ + q : ℕ) : ℤ)) = -(Δ : ℤ) - (q : ℤ) := by push_cast; omega
    rw [hexp] at h
    exact h.trans (mul_le_mul_of_nonneg_left h' (by norm_num))
  · have h := sublinear_saddle_power_bound n g x (B + (q - j)) (Δ + j) (d + q)
      hn0 hg hx hxlo hxhi (by omega)
    have h' := sublinear_large_base_deficit_power n g (B + (q - j)) (d + q) (d + q)
      hn hng (by omega) le_rfl
    have hexp : (-((Δ + j : ℕ) : ℤ)) = -(Δ : ℤ) - (j : ℤ) := by push_cast; omega
    have hxexp : ((B + (q - j) : ℕ) : ℤ) - 1 =
        (B : ℤ) - 1 + (q : ℤ) - (j : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub hj]
      ring
    rw [hexp, hxexp] at h
    exact h.trans (mul_le_mul_of_nonneg_left h' (by norm_num))

/-- (S.12) after the fixed-pattern estimate. The second inequality uses
that there is at least one actual exterior block. -/
theorem sublinear_fixed_carrier_scale (n g : ℝ) (B Δ d m b : ℕ)
    (hn : 1 ≤ n) (hng : n ≤ g) (hm : 1 ≤ m) (hb : 1 ≤ b)
    (hindex : Δ + B = m + b) (hd : d + 1 = m + b) :
    n ^ B / g ^ d ≤ g * (n / g) ^ (m + b) ∧
    g * (n / g) ^ (m + b) ≤ (n ^ 2 / g) * (n / g) ^ (m - 1) := by
  have hn0 : 0 ≤ n := by linarith
  have hg : 0 < g := by linarith
  have hrat : n / g ≤ 1 := (div_le_one hg).mpr hng
  constructor
  · calc
      _ ≤ n ^ (m + b) / g ^ d :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ hn (by omega)) (by positivity)
      _ = _ := by
        rw [div_pow, ← hd, pow_succ g d]
        field_simp
  · calc
      _ ≤ g * (n / g) ^ ((m - 1) + 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hrat (by omega)) hg.le
      _ = _ := by rw [pow_add, div_pow _ _ 2]; field_simp

end WP.V5.Stage1.CriticalMovingNumerics
