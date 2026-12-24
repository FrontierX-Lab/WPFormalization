import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.CoreTail

/-! The FULL repetition series of one actual positive primitive period is
bounded by a genuine inverse-period envelope. No systole or repetition cutoff
is imposed; this is the analytic input to the fixed-type WP consumer. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace WP.V5.Stage1.RegularizedHeat.HeatExpectation
open Set MeasureTheory
open WP.V5.Stage1.OrbitalGaussian WP.Task2.CoefficientsWindows

theorem full_repetition_norm_bound (ell C c : ℝ) (hell : 0 < ell) (hC : 0 < C)
    (z : ℂ) (hkernel : ∀ u : ℝ, ‖geodesicHeatKernel z u‖ ≤ C * Real.exp (-c * u ^ 2))
    (n : ℕ) :
    ‖cutoffHeatRepetition ell (fun _ => 0) z n‖ ≤
      (2 * C / ell) * (ell * Real.exp (-c * (((n : ℝ) + 1) * ell) ^ 2)) := by
  let u := ((n : ℝ) + 1) * ell
  have hu : 0 < u := by dsimp [u]; positivity
  have hs : 0 < Real.sinh (u / 2) := Real.sinh_pos_iff.mpr (half_pos hu)
  have hden : u / 2 ≤ Real.sinh (u / 2) := Real.self_le_sinh_iff.mpr (half_pos hu).le
  have hellu : ell ≤ u := by dsimp [u]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hfac : ell / Real.sinh (u / 2) ≤ 2 := by
    apply (div_le_iff₀ hs).mpr
    linarith
  have he : ‖cutoffHeatRepetition ell (fun _ => 0) z n‖ =
      (ell / Real.sinh (u / 2)) * ‖geodesicHeatKernel z u‖ := by
    simp only [cutoffHeatRepetition, sub_zero, mul_one]
    change ‖(ell : ℂ) * geodesicHeatKernel z u / (Real.sinh (u / 2) : ℂ)‖ = _
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hell,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    ring
  rw [he]
  have hh := mul_le_mul hfac (hkernel u) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  calc
    _ ≤ 2 * (C * Real.exp (-c * u ^ 2)) := hh
    _ = _ := by dsimp [u]; field_simp

theorem full_repetition_norm_tsum_inverse_period (ell C c : ℝ)
    (hell : 0 < ell) (hC : 0 < C) (hc : 0 < c) (z : ℂ)
    (hkernel : ∀ u : ℝ, ‖geodesicHeatKernel z u‖ ≤ C * Real.exp (-c * u ^ 2)) :
    Summable (fun n : ℕ => ‖cutoffHeatRepetition ell (fun _ => 0) z n‖) ∧
      (∑' n : ℕ, ‖cutoffHeatRepetition ell (fun _ => 0) z n‖) ≤
        C * Real.sqrt (Real.pi / c) / ell := by
  have hs := gaussian_period_sampling c ell hc hell
  have hcoef : 0 ≤ 2 * C / ell := by positivity
  have hm := hs.1.mul_left (2 * C / ell)
  have hb := full_repetition_norm_bound ell C c hell hC z hkernel
  have hf := hm.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∑' n : ℕ, (2 * C / ell) *
        (ell * Real.exp (-c * (((n : ℝ) + 1) * ell) ^ 2)) := hf.tsum_le_tsum hb hm
    _ = (2 * C / ell) *
        (∑' n : ℕ, ell * Real.exp (-c * (((n : ℝ) + 1) * ell) ^ 2)) := tsum_mul_left
    _ ≤ (2 * C / ell) * (Real.sqrt (Real.pi / c) / 2) :=
      mul_le_mul_of_nonneg_left hs.2 hcoef
    _ = _ := by ring

end WP.V5.Stage1.RegularizedHeat.HeatExpectation
