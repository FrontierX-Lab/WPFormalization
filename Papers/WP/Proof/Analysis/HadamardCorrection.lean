import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Vanishing correction factors in the finite Blaschke approximation. -/
noncomputable section
namespace WP.Analysis
open Filter
open scoped Topology

/-- The finite canonical denominator differs from one by a quantity controlled
by the root count divided by the radius. -/
theorem blaschke_correction_norm_sub_one_le
    (roots : ℕ → ℂ) (s : Finset ℕ) (R C : ℝ) (z : ℂ)
    (hR : 0 < R) (_hC : 0 ≤ C)
    (hs : ∀ n ∈ s, ‖roots n‖ ≤ R) (hc : (s.card : ℝ) ≤ C * Real.sqrt R) :
    ‖(∏ n ∈ s, (1 - (starRingEnd ℂ) (roots n) * z / (R : ℂ) ^ 2)) - 1‖ ≤
      Real.exp (C * ‖z‖ / Real.sqrt R) - 1 := by
  let δ : ℕ → ℂ := fun n => -((starRingEnd ℂ) (roots n) * z / (R : ℂ) ^ 2)
  have hnorm (n : ℕ) : ‖δ n‖ = ‖roots n‖ * ‖z‖ / R ^ 2 := by
    simp [δ, norm_pow, Complex.norm_real,
      abs_of_pos hR]
  have hsum : (∑ n ∈ s, ‖δ n‖) ≤ C * ‖z‖ / Real.sqrt R := by
    have hsq : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
    calc
      _ ≤ ∑ _n ∈ s, R * ‖z‖ / R ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        rw [hnorm]
        gcongr
        exact hs n hn
      _ = (s.card : ℝ) * (R * ‖z‖ / R ^ 2) := by simp
      _ ≤ (C * Real.sqrt R) * (R * ‖z‖ / R ^ 2) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by
        have hRs : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR.le
        field_simp
        rw [hRs]
  calc
    _ = ‖(∏ n ∈ s, (1 + δ n)) - 1‖ := by rfl
    _ ≤ Real.exp (∑ n ∈ s, ‖δ n‖) - 1 := s.norm_prod_one_add_sub_one_le δ
    _ ≤ _ := by gcongr

/-- At any fixed point, all finite Blaschke correction products tend to one
along radii going to infinity under a square-root counting estimate. -/
theorem blaschke_correction_tendsto_one
    (roots : ℕ → ℂ) (s : ℕ → Finset ℕ) (R : ℕ → ℝ) (C : ℝ) (z : ℂ)
    (hC : 0 ≤ C) (hR : ∀ k, 0 < R k) (hRtop : Tendsto R atTop atTop)
    (hs : ∀ k n, n ∈ s k → ‖roots n‖ ≤ R k)
    (hc : ∀ k, ((s k).card : ℝ) ≤ C * Real.sqrt (R k)) :
    Tendsto (fun k => ∏ n ∈ s k,
      (1 - (starRingEnd ℂ) (roots n) * z / (R k : ℂ) ^ 2)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun k => C * ‖z‖ / Real.sqrt (R k)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply, Function.comp_def] using
      (Real.tendsto_sqrt_atTop.comp hRtop).inv_tendsto_atTop.const_mul (C * ‖z‖)
  have hexp : Tendsto (fun k => Real.exp (C * ‖z‖ / Real.sqrt (R k)) - 1)
      atTop (𝓝 0) := by simpa using (Real.continuous_exp.tendsto 0 |>.comp hlim).sub_const 1
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun k => norm_nonneg _) (fun k =>
    blaschke_correction_norm_sub_one_le roots (s k) (R k) C z (hR k) hC
      (hs k) (hc k)) hexp

end WP.Analysis
