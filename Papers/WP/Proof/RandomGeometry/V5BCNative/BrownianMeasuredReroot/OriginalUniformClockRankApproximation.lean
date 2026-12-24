import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformRotatedAnchoredClock

/-! Pick deterministic ranks from the physical unit clock and use the true sample
quantile estimates to recover evaluations at any fixed clock time. -/

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

namespace WP.V5.Brownian.MeasuredReroot

/-- The rank used to approximate the desired original clock time. -/
def originalUniformClockApproxRank (n : ℕ) (t : ℝ) : Fin (n + 1) :=
  ⟨min n ⌊t * ((n : ℝ) + 1)⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem originalUniformClockApproxRank_distance (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |((originalUniformClockApproxRank n t).val : ℝ) / ((n : ℝ) + 1) - t| ≤
      1 / ((n : ℝ) + 1) := by
  let m : ℝ := (n : ℝ) + 1
  have hm : 0 < m := by dsimp [m]; positivity
  let k := ⌊t * m⌋₊
  have hLow : (k : ℝ) ≤ t * m := Nat.floor_le (mul_nonneg ht.1 hm.le)
  have hHigh : t * m < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  change |((min n k : ℕ) : ℝ) / m - t| ≤ 1 / m
  by_cases hk : k ≤ n
  · rw [min_eq_right hk]
    have hlo : (k : ℝ) / m ≤ t := (div_le_iff₀ hm).mpr hLow
    rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
    have ht' : t ≤ ((k : ℝ) + 1) / m := (le_div_iff₀ hm).mpr hHigh.le
    rw [add_div] at ht'
    linarith
  · rw [min_eq_left (le_of_not_ge hk)]
    have hlt : (n : ℝ) < k := by exact_mod_cast lt_of_not_ge hk
    have hlo : (n : ℝ) / m ≤ t := (div_le_iff₀ hm).mpr (hlt.le.trans hLow)
    rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
    have hSum : (n : ℝ) / m + 1 / m = 1 := by
      rw [← add_div, show (n : ℝ) + 1 = m from rfl, div_self hm.ne']
    linarith [ht.2]

private theorem eventually_originalUniformClockRank_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  filter_upwards [eventually_ge_atTop K] with n hn
  have hn' : (1 / ε : ℝ) < n := hK.trans_le (by exact_mod_cast hn)
  have hProd := (div_lt_iff₀ hε).mp hn'
  exact (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr (by nlinarith)

/-- In the actual rotated scalar sample with its original time-zero anchor, observations
at the deterministic approximate rank converge to the specified physical time.
The almost-sure assertion is simultaneous for all physical rotations and clock times. -/
theorem originalUniformClockSequence_ae_rotated_anchor_approx_tendsto :
    ∀ᵐ s ∂originalUniformClockSequence, ∀ a ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ =>
        sortedRotatedOriginalAnchoredClock n a s (originalUniformClockApproxRank n t))
        atTop (𝓝 t) := by
  filter_upwards [originalUniformClockSequence_ae_rotated_anchored_ordered_rank_close] with s hs
  intro a ha t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hs (ε / 2) (by positivity), eventually_originalUniformClockRank_small (ε / 2)
    (by positivity)] with n hn hSmall
  let i := originalUniformClockApproxRank n t
  let b := (i.val : ℝ) / ((n : ℝ) + 1)
  let y := sortedRotatedOriginalAnchoredClock n a s i
  have hy : |y - b| < ε / 2 := hn a ha i
  have hb : |b - t| < ε / 2 :=
    (originalUniformClockApproxRank_distance n ht).trans_lt hSmall
  rw [Real.dist_eq]
  change |y - t| < ε
  rw [show y - t = (y - b) + (b - t) by ring]
  have h := (abs_add_le (y - b) (b - t)).trans_lt (add_lt_add hy hb)
  linarith

/-- In the original radial sample, the same sequence of deterministic ranks converges
almost surely to each specified actual physical time. -/
theorem originalUniformClockSequence_ae_radial_approx_tendsto :
    ∀ᵐ s ∂originalUniformClockSequence, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => sortedOriginalUniformTimes (n + 1)
        (prefixOriginalUniformClock (n + 1) s) (originalUniformClockApproxRank n t))
        atTop (𝓝 t) := by
  filter_upwards [originalUniformClockSequence_ae_ordered_rank_close] with s hs
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hN := (tendsto_add_atTop_nat 1).eventually (hs (ε / 3) (by positivity))
  filter_upwards [hN, eventually_originalUniformClockRank_small (ε / 3) (by positivity)]
    with n hn hSmall
  let i := originalUniformClockApproxRank n t
  let b := (i.val : ℝ) / ((n : ℝ) + 1)
  let c := ((i.val : ℝ) + 1) / ((n : ℝ) + 1)
  let y := sortedOriginalUniformTimes (n + 1) (prefixOriginalUniformClock (n + 1) s) i
  have hy : |y - c| < ε / 3 := by simpa only [Nat.cast_add, Nat.cast_one] using hn i
  have hb : |b - t| < ε / 3 :=
    (originalUniformClockApproxRank_distance n ht).trans_lt hSmall
  have hc : c - b = 1 / ((n : ℝ) + 1) := by
    dsimp [b, c]
    rw [add_div]
    ring
  have hcb : |c - b| < ε / 3 := by rw [hc, abs_of_nonneg (by positivity)]; exact hSmall
  rw [Real.dist_eq]
  change |y - t| < ε
  rw [show y - t = (y - c) + (c - b) + (b - t) by ring]
  have hTriangle := (abs_add_le ((y - c) + (c - b)) (b - t)).trans
    (add_le_add (abs_add_le (y - c) (c - b)) le_rfl)
  exact hTriangle.trans_lt (by linarith)

end WP.V5.Brownian.MeasuredReroot
