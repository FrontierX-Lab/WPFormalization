import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeProportionalBlocks

/-! Actual grid times and physical scaling for proportional original traversal blocks. -/

noncomputable section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1

/-- The limiting time at the start of an original proportional block. -/
def actualMarkedBridgeProportionalTime {r : ℕ} (a : Fin r → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hA : ∑ j, a j ≤ 1) (j : Fin r) : ArityTime :=
  ⟨∑ b ∈ Finset.Iio j, a b, Finset.sum_nonneg fun b _ => ha b,
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => ha b)).trans hA⟩

/-- The original rounded block grid converges to the designated physical time vector. -/
theorem actualMarkedBridgeProportionalTime_tendsto {r : ℕ} (a : Fin r → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hA : ∑ j, a j ≤ 1) :
    Tendsto (fun n j =>
      let l (b : Fin r) := actualMarkedBridgeProportionalLength n (a b)
      let k := actualMarkedBridgeProportionalTerminal n a
      actualMarkedBridgeBlockTime l ((∑ b, l b) + k) (Nat.le_add_right _ _) j)
      atTop (𝓝 (actualMarkedBridgeProportionalTime a ha hA)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_subtype_rng.mpr
  have h := tendsto_finsetSum (Finset.Iio j) (fun b _ =>
    actualMarkedBridgeProportionalLength_ratio_tendsto (ha b))
  apply h.congr'
  filter_upwards with n
  change (∑ b ∈ Finset.Iio j, (actualMarkedBridgeProportionalLength n (a b) : ℝ) / n) =
    (actualMarkedBridgeBlockStart (fun b => actualMarkedBridgeProportionalLength n (a b)) j : ℝ) /
      (((∑ b, actualMarkedBridgeProportionalLength n (a b)) +
        actualMarkedBridgeProportionalTerminal n a : ℕ) : ℝ)
  rw [actualMarkedBridgeProportionalLength_sum_add_terminal a ha hA, actualMarkedBridgeBlockStart,
    Nat.cast_sum, Finset.sum_div]

/-- Height rescalings of the actual proportional pieces converge to their square-root shares. -/
theorem actualMarkedBridgeProportionalHeightScale_tendsto {r : ℕ} (a : Fin r → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hA : ∑ j, a j ≤ 1) :
    Tendsto (fun n j =>
      let l (b : Fin r) := actualMarkedBridgeProportionalLength n (a b)
      let k := actualMarkedBridgeProportionalTerminal n a
      Real.sqrt (l j : ℝ) / Real.sqrt (((∑ b, l b) + k : ℕ) : ℝ))
      atTop (𝓝 (fun j => Real.sqrt (a j))) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply (actualMarkedBridgeProportionalLength_ratio_tendsto (ha j)).sqrt.congr'
  filter_upwards with n
  change Real.sqrt ((actualMarkedBridgeProportionalLength n (a j) : ℝ) / n) =
    Real.sqrt (actualMarkedBridgeProportionalLength n (a j) : ℝ) /
      Real.sqrt (((∑ b, actualMarkedBridgeProportionalLength n (a b)) +
        actualMarkedBridgeProportionalTerminal n a : ℕ) : ℝ)
  rw [actualMarkedBridgeProportionalLength_sum_add_terminal a ha hA, Real.sqrt_div (by positivity)]

/-- The limiting residual length ratio, block scales, and true full centered endpoint. -/
def actualMarkedBridgeProportionalParameters {r : ℕ} (a : Fin r → ℝ) (z₀ : ℝ × ℝ) :
    MarkedBridgeMultiblockParameters r :=
  let s := 1 - ∑ j, a j
  (1 / s, Real.sqrt (1 / s), fun j => Real.sqrt (a j / s), z₀)

/-- The Gaussian conditional-kernel parameters of the actual integer blocks converge to the
parameters of the intended continuous time partition. -/
theorem actualMarkedBridgeProportionalParameters_tendsto {r : ℕ} (a : Fin r → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hA : ∑ j, a j < 1)
    (z : ℕ → ℤ × ℤ) {z₀ : ℝ × ℝ}
    (hz : Tendsto (fun n => actualMarkedBridgeScaledEndpoint n (z n)) atTop (𝓝 z₀)) :
    Tendsto (fun n => actualMarkedBridgeMultiblockParameters
      (fun j => actualMarkedBridgeProportionalLength n (a j))
      (actualMarkedBridgeProportionalTerminal n a) (z n))
      atTop (𝓝 (actualMarkedBridgeProportionalParameters a z₀)) := by
  let l (n : ℕ) (j : Fin r) := actualMarkedBridgeProportionalLength n (a j)
  let k (n : ℕ) := actualMarkedBridgeProportionalTerminal n a
  let s := 1 - ∑ j, a j
  have hs : 0 < s := sub_pos.mpr hA
  have hK := actualMarkedBridgeProportionalTerminal_ratio_tendsto a ha hA.le
  have hOne : Tendsto (fun n : ℕ => (1 : ℝ) / ((k n : ℝ) / n)) atTop (𝓝 (1 / s)) :=
    tendsto_const_nhds.div hK hs.ne'
  have hTotal : Tendsto (fun n : ℕ => (n : ℝ) / (k n : ℝ)) atTop (𝓝 (1 / s)) := by
    simpa only [one_div_div, one_mul] using hOne
  have hBlock (j : Fin r) : Tendsto (fun n : ℕ => Real.sqrt (l n j : ℝ) / Real.sqrt (k n : ℝ))
      atTop (𝓝 (Real.sqrt (a j / s))) := by
    have h := ((actualMarkedBridgeProportionalLength_ratio_tendsto (ha j)).div hK hs.ne').sqrt
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    change Real.sqrt (((l n j : ℝ) / n) / ((k n : ℝ) / n)) =
      Real.sqrt (l n j : ℝ) / Real.sqrt (k n : ℝ)
    rw [div_div_div_cancel_right₀ hn', Real.sqrt_div (by positivity)]
  have hTSqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) / Real.sqrt (k n : ℝ))
      atTop (𝓝 (Real.sqrt (1 / s))) := by
    exact hTotal.sqrt.congr (fun n => Real.sqrt_div (by positivity) _)
  have h := hTotal.prodMk_nhds (hTSqrt.prodMk_nhds ((tendsto_pi_nhds.mpr hBlock).prodMk_nhds hz))
  apply h.congr'
  filter_upwards with n
  unfold actualMarkedBridgeMultiblockParameters
  rw [actualMarkedBridgeProportionalLength_sum_add_terminal a ha hA.le]

end WP.V5.Brownian.BC.OrdinaryOffspring
