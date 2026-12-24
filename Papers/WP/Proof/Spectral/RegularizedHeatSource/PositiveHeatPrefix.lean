import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! The (t^{-1/2}) heat estimate from a square-root spectral prefix
bound, for the positive low-energy measure used in (V.15). -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.RegularizedHeat

open Set MeasureTheory Filter Real
open scoped Topology ENNReal NNReal

theorem positive_heat_bound_of_sqrt_prefix (μ : Measure ℝ≥0)
    (C : ℝ) (hC : 0 ≤ C)
    (hPrefix : ∀ u : ℝ≥0, μ (Iic u) ≤ ENNReal.ofReal (C * sqrt (u : ℝ)))
    (t : ℝ) (ht : 0 < t) :
    (∫⁻ x : ℝ≥0, ENNReal.ofReal (exp (-t*(x : ℝ))) ∂μ) ≤
      ENNReal.ofReal ((C / sqrt t) * ∑' j : ℕ, (2*exp (-1))^j) := by
  let q := exp (-1)
  let radius (j : ℕ) : ℝ≥0 := ⟨((j : ℝ)+1)/t, by positivity⟩
  let bin (j : ℕ) := Iic (radius j)
  let part (j : ℕ) := (bin j).indicator (fun _ : ℝ≥0 => ENNReal.ofReal (q^j))
  have hq₀ : 0 < q := exp_pos _
  have hq₁ : 2*q < 1 := by
    have h : (2 : ℝ) < exp 1 := by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    dsimp [q]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _), one_mul]
    exact h
  have hDominates (x : ℝ≥0) : ENNReal.ofReal (exp (-t*(x:ℝ))) ≤ ∑' j : ℕ, part j x := by
    let j := ⌊t*(x:ℝ)⌋₊
    have hlow : (j : ℝ) ≤ t*(x:ℝ) := Nat.floor_le (mul_nonneg ht.le x.property)
    have hupp : t*(x:ℝ) < (j : ℝ)+1 := Nat.lt_floor_add_one _
    have hMem : x ∈ bin j := by
      change (x : ℝ) ≤ ((j:ℝ)+1)/t
      apply (le_div_iff₀ ht).mpr
      simpa only [mul_comm] using hupp.le
    have he : exp (-(j : ℝ)) = q^j := by
      rw [show -(j:ℝ) = (j:ℝ)*(-1) by ring, exp_nat_mul]
    apply le_trans _ (ENNReal.le_tsum (f := fun j => part j x) j)
    rw [show part j x = ENNReal.ofReal (q^j) from indicator_of_mem hMem _ , ← he]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))
  have hpart (j : ℕ) : Measurable (part j) := measurable_const.indicator measurableSet_Iic
  have hSummable : Summable (fun j : ℕ => (C/sqrt t)*(2*q)^j) := by
    apply Summable.mul_left
    exact summable_geometric_of_abs_lt_one (by simpa [abs_of_pos (by positivity : 0 < 2*q)] using hq₁)
  have hPow (j : ℕ) : j+1 ≤ 2^j := by
    induction j with
    | zero => simp
    | succ j ih =>
        have h1 : 1 ≤ 2^j := (Nat.succ_le_succ (Nat.zero_le j)).trans ih
        simpa [Nat.succ_eq_add_one,pow_succ,Nat.mul_two,add_assoc] using Nat.add_le_add ih h1
  have hSqrt (j : ℕ) : sqrt ((radius j : ℝ)) ≤ (2:ℝ)^j / sqrt t := by
    change sqrt (((j:ℝ)+1)/t) ≤ _
    rw [Real.sqrt_div (by positivity : 0 ≤ (j : ℝ)+1)]
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    have hj : (1 : ℝ) ≤ (j : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
    calc
      _ ≤ (j : ℝ)+1 := by
        exact (sqrt_le_iff).mpr ⟨by positivity,by nlinarith [sq_nonneg ((j : ℝ)+1-1)]⟩
      _ ≤ _ := by exact_mod_cast hPow j
  calc
    _ ≤ ∫⁻ x, ∑' j : ℕ, part j x ∂μ := lintegral_mono hDominates
    _ = ∑' j : ℕ, ∫⁻ x, part j x ∂μ := lintegral_tsum (fun j => (hpart j).aemeasurable)
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((C/sqrt t)*(2*q)^j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      change (∫⁻ x, (bin j).indicator (fun _ => ENNReal.ofReal (q^j)) x ∂μ) ≤ _
      rw [lintegral_indicator measurableSet_Iic, lintegral_const, Measure.restrict_apply_univ]
      calc
        _ ≤ ENNReal.ofReal (q^j) * ENNReal.ofReal (C * sqrt ((radius j : ℝ))) := by
          gcongr
          exact hPrefix (radius j)
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hq₀.le j)]
          apply ENNReal.ofReal_le_ofReal
          calc
            _ ≤ q^j * (C * ((2:ℝ)^j / sqrt t)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSqrt j) hC) (pow_nonneg hq₀.le j)
            _ = _ := by rw [mul_pow]; ring
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hSummable, tsum_mul_left]

end WP.V5.Stage1.RegularizedHeat
