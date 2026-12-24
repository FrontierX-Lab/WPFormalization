import Papers.WP.Proof.Analysis.GammaDiscreteTail

/-! A quantitative first-correction consequence of a discrete equation with
cubic forcing. All assumptions refer to the actual equation and the weaker
leading error; the quadratic conclusion is proved by telescoping. -/
noncomputable section
namespace WP.Analysis
open Filter
open scoped Topology

theorem firstCorrection_denominator_bound (x : ℝ) (hx : 2 ≤ x) :
    x ^ 2 ≤ 16 * x ^ 2 - 1 := by nlinarith [sq_nonneg (x - 2)]

theorem firstCorrection_rational_step (x : ℝ) (hx : 2 ≤ x) :
    |1 / (16 * x * (x + 1)) - 1 / (16 * x ^ 2 - 1)| ≤ 2 / x ^ 3 := by
  have hx0 : 0 < x := by linarith
  have hd : 0 < 16 * x^2 - 1 := lt_of_lt_of_le (sq_pos_of_pos hx0)
    (firstCorrection_denominator_bound x hx)
  have he : 1 / (16 * x * (x + 1)) - 1 / (16 * x^2 - 1) =
      -((16 * x + 1) / (16 * x * (x + 1) * (16 * x^2 - 1))) := by
    field_simp
    ring
  rw [he, abs_neg, abs_of_nonneg (by positivity)]
  calc
    (16 * x + 1) / (16 * x * (x + 1) * (16 * x^2 - 1)) ≤
        (17 * x) / (16 * x * x * x^2) := by
      gcongr
      · linarith
      · linarith
      · exact firstCorrection_denominator_bound x hx
    _ = (17 / 16) / x^3 := by field_simp
    _ ≤ 2 / x^3 := by gcongr; norm_num

theorem firstCorrection_residual_step (x y z K E : ℝ) (hx : 2 ≤ x)
    (hK : 0 ≤ K) (_hE : 0 ≤ E)
    (hlead : |y - 1| ≤ K / x)
    (hstep : |z - y - y / (16 * x^2 - 1)| ≤ E / x^3) :
    |(y - (1 - 1 / (16 * x))) - (z - (1 - 1 / (16 * (x + 1))))| ≤
      (E + K + 2) / x^3 := by
  have hx0 : 0 < x := by linarith
  have hd : 0 < 16 * x^2 - 1 := lt_of_lt_of_le (sq_pos_of_pos hx0)
    (firstCorrection_denominator_bound x hx)
  have hp : |(y - 1) / (16 * x^2 - 1)| ≤ K / x^3 := by
    rw [abs_div, abs_of_pos hd]
    calc
      |y - 1| / (16 * x^2 - 1) ≤ (K / x) / x^2 := by
        gcongr
        exact firstCorrection_denominator_bound x hx
      _ = K / x^3 := by ring
  have he : (y - (1 - 1 / (16 * x))) - (z - (1 - 1 / (16 * (x + 1)))) =
      -(z - y - y / (16 * x^2 - 1)) - (y - 1) / (16 * x^2 - 1) +
        (1 / (16 * x * (x + 1)) - 1 / (16 * x^2 - 1)) := by
    field_simp
    ring
  rw [he]
  calc
    _ ≤ |z - y - y / (16 * x^2 - 1)| + |(y - 1) / (16 * x^2 - 1)| +
        |1 / (16 * x * (x + 1)) - 1 / (16 * x^2 - 1)| := by
      calc
        _ ≤ |-(z - y - y / (16 * x^2 - 1)) - (y - 1) / (16 * x^2 - 1)| +
          |1 / (16 * x * (x + 1)) - 1 / (16 * x^2 - 1)| := abs_add_le _ _
        _ ≤ _ := by
          apply add_le_add_left
          have h := abs_sub (-(z - y - y / (16 * x^2 - 1)))
            ((y - 1) / (16 * x^2 - 1))
          rw [abs_neg] at h
          exact h
    _ ≤ E / x^3 + K / x^3 + 2 / x^3 :=
      add_le_add (add_le_add hstep hp) (firstCorrection_rational_step x hx)
    _ = _ := by ring

theorem firstCorrection_exact_shift (x : ℝ) (hx : 2 ≤ x) :
    |(1 - 1 / (16 * x)) - (1 - 1 / (8 * (2 * x - 3 / 2)))| ≤ 1 / x^2 := by
  have hx0 : 0 < x := by linarith
  have hd : 0 < 16 * x - 12 := by linarith
  have he : (1 - 1 / (16 * x)) - (1 - 1 / (8 * (2 * x - 3 / 2))) =
      12 / (16 * x * (16 * x - 12)) := by
    rw [show 8 * (2 * x - 3 / 2) = 16 * x - 12 by ring]
    field_simp
    ring
  rw [he, abs_of_pos (by positivity)]
  calc
    12 / (16 * x * (16 * x - 12)) ≤ 12 / (16 * x * x) := by gcongr; linarith
    _ = (3 / 4) / x^2 := by field_simp; norm_num
    _ ≤ 1 / x^2 := by gcongr; norm_num

/-- A weaker leading error plus a cubic defect in the exact normalized
recurrence proves the original shifted first correction with quadratic error. -/
theorem firstCorrection_of_leading_of_cubic_difference
    (u : ℕ → ℝ) (K E : ℝ) (N : ℕ) (hK : 0 ≤ K) (hE : 0 ≤ E) (hN : 2 ≤ N)
    (hlead : ∀ n ≥ N, |u n - 1| ≤ K / (n : ℝ))
    (hstep : ∀ n ≥ N, |u (n + 1) - u n - u n / (16 * (n : ℝ)^2 - 1)| ≤
      E / (n : ℝ)^3) :
    ∀ g ≥ N, |u g - (1 - 1 / (8 * (2 * (g : ℝ) - 3 / 2)))| ≤
      (2 * (E + K + 2) + 1) / (g : ℝ)^2 := by
  have hu : Tendsto u atTop (𝓝 1) := by
    apply tendsto_sub_nhds_zero_iff.mp
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat K)
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [Real.norm_eq_abs] using hlead n hn
  have hrecip : Tendsto (fun n : ℕ => 1 / (16 * (n : ℝ))) atTop (𝓝 0) := by
    have he : (fun n : ℕ => 1 / (16 * (n : ℝ))) =
        (fun n : ℕ => (1 / 16 : ℝ) / (n : ℝ)) := by funext n; ring
    rw [he]
    exact tendsto_const_div_atTop_nhds_zero_nat (1 / 16)
  have hr : Tendsto (fun n : ℕ => u n - (1 - 1 / (16 * (n : ℝ)))) atTop (𝓝 0) := by
    simpa only [sub_zero, sub_self] using hu.sub ((tendsto_const_nhds (x := (1 : ℝ))).sub hrecip)
  intro g hg
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast (hN.trans hg)
  let r (n : ℕ) := u (n + g) - (1 - 1 / (16 * ((n + g : ℕ) : ℝ)))
  have hlim : Tendsto r atTop (𝓝 0) := hr.comp (tendsto_add_atTop_nat g)
  have htail : |u g - (1 - 1 / (16 * (g : ℝ)))| ≤
      2 * (E + K + 2) / (g : ℝ)^2 := by
    have h := abs_le_of_tendsto_zero_of_cubic_step r g (E + K + 2)
      (by linarith) (by linarith) hlim (fun n => ?_)
    · simpa [r] using h
    · have hn : N ≤ n + g := by omega
      have hnR : (2 : ℝ) ≤ ((n + g : ℕ) : ℝ) := by exact_mod_cast hN.trans hn
      simpa only [r, Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
        firstCorrection_residual_step ((n + g : ℕ) : ℝ) (u (n + g)) (u (n + g + 1))
          K E hnR hK hE (hlead (n + g) hn) (hstep (n + g) hn)
  calc
    _ ≤ |u g - (1 - 1 / (16 * (g : ℝ)))| +
        |(1 - 1 / (16 * (g : ℝ))) - (1 - 1 / (8 * (2 * (g : ℝ) - 3 / 2)))| :=
      abs_sub_le _ _ _
    _ ≤ 2 * (E + K + 2) / (g : ℝ)^2 + 1 / (g : ℝ)^2 :=
      add_le_add htail (firstCorrection_exact_shift g hgR)
    _ = _ := by ring

end WP.Analysis
