import Papers.WP.Proof.Spectral.Huang.OddRates

/-! Error budget with a point-dependent cusp count. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.OriginalDetector

open WP.External DetectorProof CriticalMeanProof Real Polynomial Set MeasureTheory

private theorem abs_budget {x y u v : ℝ} (hx : |x| ≤ u) (hy : |y| ≤ v) :
    x * y ≤ u * v := by
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem odd_trace_budget {g n Q : ℕ} (hg : 3 ≤ g) (hn : n ≤ g) (hQ : Q ^ 2 ≤ g)
    {r Y I J M δ a Z i j x t u : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2 * g + (n : ℝ))
    (hY : 1 ≤ Y) (hI : 0 ≤ I) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hi : |i| ≤ I * δ) (hj : |j| ≤ J * (Q : ℝ)^2 * δ)
    (ht : |t - u| ≤ M * δ) (hu : |u| ≤ a * Z)
    (hx : 0 ≤ (surfaceArea g n - r / Y) * i + r * j + x -
      (1 - r / (surfaceArea g n * Y)) * u) :
    -((6 * π * I + 3 * J + M) * (g : ℝ)^2 * δ + (a * Z) / Y) ≤ x - t := by
  have hg' : (3 : ℝ) ≤ g := by exact_mod_cast hg
  have hn' : (n : ℝ) ≤ g := by exact_mod_cast hn
  have hQ' : (Q : ℝ)^2 ≤ g := by exact_mod_cast hQ
  have hA : r ≤ surfaceArea g n := by
    unfold surfaceArea
    nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) n]
  have hY' : 0 < Y := by linarith
  have h₀ : 0 < surfaceArea g n := surfaceArea_pos g n hg
  have h₁ : |surfaceArea g n - r / Y| ≤ 6 * π * (g : ℝ)^2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_self hr hY).trans hA))]
    apply (sub_le_self _ (div_nonneg hr hY'.le)).trans
    unfold surfaceArea
    have hh : 2 * (g : ℝ) - 2 + n ≤ 3 * (g : ℝ)^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * π)).trans_eq (by ring)
  have h₂ : |r| ≤ 3 * (g : ℝ) := by rw [abs_of_nonneg hr]; linarith
  have h₃ : |r / (surfaceArea g n * Y)| ≤ 1 / Y := by
    rw [abs_of_nonneg (div_nonneg hr (by positivity)), div_le_div_iff₀ (by positivity) hY',
      one_mul]
    exact mul_le_mul_of_nonneg_right hA hY'.le
  have hi' := abs_budget h₁ hi
  have hj' := (abs_budget h₂ hj).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ' hJ) hδ) (by positivity))
  have hm' := (le_abs_self _).trans (ht.trans
    (le_mul_of_one_le_left (mul_nonneg hM hδ) (by nlinarith : 1 ≤ (g : ℝ)^2)))
  have hu' := abs_budget h₃ hu
  rw [one_div, inv_mul_eq_div] at hu'
  linarith only [hx, hi', hj', hm', hu']

theorem quadratic_top_nonnegative (a b c : ℝ)
    (h : ∀ n : ℕ, Odd n → 0 ≤ a + (n : ℝ) * b + (n.choose 2 : ℝ) * c) : 0 ≤ c := by
  by_contra! hneg
  obtain ⟨r, hr⟩ := exists_nat_gt ((|a| + b) / (-c))
  have hr' := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hr
  have hbound : b + (r : ℝ) * c < -|a| := by linarith
  have hchoose : (2 * r + 1).choose 2 = (2 * r + 1) * r := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, ← Nat.mul_assoc, mul_right_comm,
      Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have he := h (2 * r + 1) ⟨r, rfl⟩
  rw [hchoose, Nat.cast_mul] at he
  have hnat : (1 : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*r+1)
  have hb : b + (r : ℝ) * c ≤ 0 := hbound.le.trans (neg_nonpos.mpr (abs_nonneg _))
  have hw := mul_le_mul_of_nonpos_right hnat hb
  linarith only [he, hw, hbound, le_abs_self a]

end WP.V5.Spectral.OriginalDetector
