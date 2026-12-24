import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

/-! Scalar estimates in the proof of the relative geodesic comparison. -/

noncomputable section

open Filter
open scoped ENNReal Topology

namespace WP.Spectral.RelativeGeodesic

/-- The comparison bound, evaluated by continuity when there is no internal cut. -/
def relativeBound (a H : ℝ≥0∞) : ℝ≥0∞ :=
  (a / H + (a + 2))⁻¹

/-- Eliminate the length of the intermediate closed interface and take the
limit of the two errors for a single relative cut. -/
theorem cut_ratio_of_surgery {a h L m : ℝ} {length lengthError areaError : ℕ → ℝ}
    (ha : 0 < a) (hh : 0 ≤ h) (hm : 0 < m)
    (herrL : Tendsto lengthError atTop (𝓝 0)) (herrA : Tendsto areaError atTop (𝓝 0))
    (hclosed : ∀ᶠ j in atTop, length j ≤ a * L + lengthError j)
    (hgeodesic : ∀ᶠ j in atTop, h * (m - 2 * L - length j - areaError j) ≤ length j) :
    h / (a + (a + 2) * h) ≤ L / m := by
  have hden : 0 < a + (a + 2) * h := by positivity
  have hlim : Tendsto (fun j => (a + (a + 2) * h) * L +
      (1 + h) * lengthError j + h * areaError j) atTop (𝓝 ((a + (a + 2) * h) * L)) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul herrL)).add
      (tendsto_const_nhds.mul herrA)
  have hbound : h * m ≤ (a + (a + 2) * h) * L := by
    apply ge_of_tendsto hlim
    filter_upwards [hclosed, hgeodesic] with j hlen hgeo
    have hmul := mul_le_mul_of_nonneg_left hlen (show 0 ≤ 1 + h by linarith)
    linarith only [hgeo, hmul]
  rw [div_le_div_iff₀ hden hm]
  simpa only [mul_comm] using hbound

theorem relativeBound_ofReal {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) :
    relativeBound (ENNReal.ofReal a) (ENNReal.ofReal h) =
      ENNReal.ofReal (h / (a + (a + 2) * h)) := by
  rw [relativeBound, show ENNReal.ofReal a + 2 = ENNReal.ofReal (a + 2) by
    rw [ENNReal.ofReal_add ha.le (by norm_num)]
    norm_num]
  by_cases hz : h = 0
  · simp [hz, ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr ha)]
  have hh' : 0 < h := lt_of_le_of_ne hh (Ne.symm hz)
  rw [← ENNReal.ofReal_div_of_pos hh', ← ENNReal.ofReal_add
    (div_nonneg ha.le hh) (by linarith : 0 ≤ a + 2), ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  have hden : 0 < a + (a + 2) * h := by positivity
  field_simp

/-- Use the finite thresholds and the limiting value at the empty infimum. -/
theorem relativeBound_le_of_finite_thresholds {a : ℝ} (ha : 0 < a) (H s : ℝ≥0∞)
    (h : ∀ u : ℝ, 0 ≤ u → ENNReal.ofReal u ≤ H →
      ENNReal.ofReal (u / (a + (a + 2) * u)) ≤ s) :
    relativeBound (ENNReal.ofReal a) H ≤ s := by
  by_cases ht : H = ⊤
  · subst H
    have htend : Tendsto (fun j : ℝ => (ENNReal.ofReal a / ENNReal.ofReal j +
        (ENNReal.ofReal a + 2))⁻¹) atTop (𝓝 (relativeBound (ENNReal.ofReal a) ⊤)) := by
      exact tendsto_inv_iff.mpr ((ENNReal.Tendsto.const_div ENNReal.tendsto_ofReal_atTop
        (Or.inr ENNReal.ofReal_ne_top)).add tendsto_const_nhds)
    apply le_of_tendsto htend
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with j hj
    exact (relativeBound_ofReal ha hj).trans_le (h j hj le_top)
  · rw [← ENNReal.ofReal_toReal ht, relativeBound_ofReal ha ENNReal.toReal_nonneg]
    exact h H.toReal ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal ht])

/-- The collar factor is at most two throughout the indicated cutoff range. -/
theorem collar_factor_small {δ : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 2 * Real.arsinh 1) :
    let w := Real.arsinh (1 / Real.sinh (δ / 2))
    0 < 1 + δ / (2 * w) ∧ 1 + δ / (2 * w) ≤ 2 := by
  have hs : 0 < Real.sinh (δ / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hs₁ : Real.sinh (δ / 2) ≤ 1 := by
    rw [← Real.sinh_arsinh 1, Real.sinh_le_sinh]
    linarith
  have hw : δ / 2 ≤ Real.arsinh (1 / Real.sinh (δ / 2)) := calc
    δ / 2 = Real.arsinh (Real.sinh (δ / 2)) := (Real.arsinh_sinh _).symm
    _ ≤ Real.arsinh (1 / Real.sinh (δ / 2)) := by
      rw [Real.arsinh_le_arsinh, le_div_iff₀ hs]
      calc
        Real.sinh (δ / 2) * Real.sinh (δ / 2) ≤ 1 * Real.sinh (δ / 2) :=
          mul_le_mul_of_nonneg_right hs₁ hs.le
        _ ≤ 1 := by simpa using hs₁
  dsimp
  have hw' : 0 < 2 * Real.arsinh (1 / Real.sinh (δ / 2)) := by linarith
  refine ⟨by positivity, ?_⟩
  have hdiv : δ / (2 * Real.arsinh (1 / Real.sinh (δ / 2))) ≤ 1 :=
    (div_le_iff₀ hw').mpr (by linarith)
  linarith

/-- Obtain the absolute constant once the two relative inequalities hold. -/
theorem gap_lower_bound {a u hN gap : ℝ}
    (ha : 0 < a) (ha₂ : a ≤ 2) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hhN : u / (a + (a + 2) * u) ≤ hN) (hgap : hN ^ 2 / 4 ≤ gap) :
    u ^ 2 / 144 ≤ gap := by
  have hden : 0 < a + (a + 2) * u := by positivity
  have hden₆ : a + (a + 2) * u ≤ 6 := by
    have huu := mul_le_mul_of_nonneg_right (show a + 2 ≤ 4 by linarith) hu.le
    linarith
  have hu₆ : u / 6 ≤ hN :=
    (div_le_div_of_nonneg_left hu.le hden hden₆).trans hhN
  have hsq : (u / 6) ^ 2 ≤ hN ^ 2 := by gcongr
  linarith

end WP.Spectral.RelativeGeodesic
