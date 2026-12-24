import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningLength
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The logarithmic cutoff in the numerical upper bound of (Q.3). -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set Filter
open scoped Topology

/-- The rounding of the source logarithmic depth threshold. -/
def qPruningDepthCutoff (n : ℕ) (C₀ : ℝ) : ℕ := ⌈C₀ * Real.log ((n : ℝ) + 2)⌉₊

/-- The source upper bound `B n (C δ²)^r` is negligible at
`r = ⌈C₀ log(n + 2)⌉`, for every fixed positive logarithmic multiplier. -/
theorem qPruningDepth_majorant_tendsto_zero (B C C₀ : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hC₀ : 0 < C₀) :
    Tendsto (fun n : ℕ =>
      B * (n : ℝ) * (C * qPruningLength n ^ 2) ^ qPruningDepthCutoff n C₀) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hδ : Tendsto qPruningLength atTop (𝓝 0) := hlog.inv_tendsto_atTop
  have hsmall : ∀ᶠ n in atTop, C * qPruningLength n ^ 2 ≤ Real.exp (-2 / C₀) := by
    have h := (hδ.pow 2).const_mul C
    simp only [zero_pow (show (2 : ℕ) ≠ 0 by decide), mul_zero] at h
    exact (h.eventually_lt_const (Real.exp_pos _)).mono (fun _ h => h.le)
  have hupper := hnat.const_div_atTop B
  apply squeeze_zero' _ _ hupper
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [hsmall] with n hs
    let L := Real.log ((n : ℝ) + 2)
    let r := qPruningDepthCutoff n C₀
    have hr : C₀ * L ≤ (r : ℝ) := Nat.le_ceil _
    have hExp : Real.exp (-2 / C₀) ^ r ≤ 1 / ((n : ℝ) + 2)^2 := by
      rw [← Real.exp_nat_mul]
      calc
        _ ≤ Real.exp (-(2 * L)) := Real.exp_le_exp.mpr (by
          have h := mul_le_mul_of_nonneg_right hr (show 0 ≤ 2 / C₀ by positivity)
          have hcancel : (C₀ * L) * (2 / C₀) = 2 * L := by field_simp
          rw [hcancel] at h
          rw [neg_div, mul_neg]
          linarith)
        _ = _ := by
          rw [Real.exp_neg, two_mul, Real.exp_add]
          dsimp [L]
          rw [Real.exp_log (by positivity), inv_eq_one_div, pow_two]
    have hn : (n : ℝ) / ((n : ℝ) + 2)^2 ≤ 1 / ((n : ℝ) + 2) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith
    change B * (n : ℝ) * (C * qPruningLength n ^ 2) ^ r ≤ B / ((n : ℝ) + 2)
    calc
      _ ≤ B * (n : ℝ) * Real.exp (-2 / C₀) ^ r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) (by positivity)
      _ ≤ B * (n : ℝ) * (1 / ((n : ℝ) + 2)^2) :=
        mul_le_mul_of_nonneg_left hExp (by positivity)
      _ = B * ((n : ℝ) / ((n : ℝ) + 2)^2) := by ring
      _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hn hB

end WP.V5.EndpointCuts
