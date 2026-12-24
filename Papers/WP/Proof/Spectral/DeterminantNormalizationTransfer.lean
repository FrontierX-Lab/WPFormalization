import Mathlib

/-!
The final normalization transfer in v5 Corollary 19.5. The actual heat,
Selberg, Mellin, endpoint and positivity arguments remain separate inputs;
this file does not postulate them as an external mathematical interface.
-/

noncomputable section

namespace WP.Spectral

open Filter MeasureTheory
open scoped Topology

universe u

/-- L¹ convergence is stable under division by deterministic scalars with
a nonzero limit, even when the probability spaces vary with the index. -/
theorem l1_div_deterministic_tendsto
    {Ω : ℕ → Type u} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (B : ∀ k, Ω k → ℝ) (r : ℕ → ℝ)
    (hB : ∀ k, Integrable (B k) (μ k))
    {a b : ℝ} (ha : a ≠ 0)
    (hr : Tendsto r atTop (𝓝 a))
    (hL1 : Tendsto (fun k => ∫ x, |B k x - b| ∂μ k) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, |B k x / r k - b / a| ∂μ k)
      atTop (𝓝 0) := by
  have hscaled : Tendsto
      (fun k => (∫ x, |B k x - b| ∂μ k) / |r k|) atTop (𝓝 0) := by
    have hdiv := hL1.div hr.abs (abs_ne_zero.mpr ha)
    rw [zero_div] at hdiv
    exact hdiv.congr (fun _ => rfl)
  have hconstant : Tendsto (fun k => |b / r k - b / a|) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := b)).div hr ha).sub
      (tendsto_const_nhds (x := b / a))).abs
  apply squeeze_zero (fun k => integral_nonneg (fun _ => abs_nonneg _)) _
    (by simpa using hscaled.add hconstant)
  intro k
  calc
    (∫ x, |B k x / r k - b / a| ∂μ k) ≤
        ∫ x, |(B k x - b) / r k| + |b / r k - b / a| ∂μ k := by
      apply integral_mono (((hB k).div_const (r k)).sub (integrable_const _)).abs
        ((((hB k).sub (integrable_const b)).div_const (r k)).abs.add
          (integrable_const _))
      intro x
      simpa only [Pi.sub_apply, Pi.add_apply, sub_div] using
        abs_sub_le (B k x / r k) (b / r k) (b / a)
    _ = (∫ x, |B k x - b| ∂μ k) / |r k| + |b / r k - b / a| := by
      have hadd :
          (∫ x, |(B k x - b) / r k| + |b / r k - b / a| ∂μ k) =
            (∫ x, |(B k x - b) / r k| ∂μ k) +
              ∫ _ : Ω k, |b / r k - b / a| ∂μ k := by
        simpa only [Pi.sub_apply] using
          integral_add (((hB k).sub (integrable_const b)).div_const (r k)).abs
            (integrable_const |b / r k - b / a|)
      rw [hadd]
      simp_rw [abs_div]
      rw [integral_div]
      simp

/-- The exact single-surface identity gives this normalization relation.
Both `n` and `area` are genuinely nonzero, not formal divisions by zero. -/
theorem geometric_determinant_normalized_identity
    (logDet logZ area n E I a : ℝ)
    (hn : n ≠ 0) (harea : area ≠ 0)
    (hexact : logDet = area * E + logZ) :
    logDet / area - (E - I / a) =
      (logZ / n) / (area / n) - (-I) / a := by
  rw [hexact]
  field_simp
  ring

/-- Once the paper's actual Selberg-derivative L¹ limit and its exact
Mellin identity are proved, this supplies the determinant normalization.
Neither analytic statement is asserted to be proved by this transfer. -/
theorem determinant_l1_of_selberg_l1
    {Ω : ℕ → Type u} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (logDet logZ : ∀ k, Ω k → ℝ) (area n : ℕ → ℝ)
    (hZ : ∀ k, Integrable (fun x => logZ k x / n k) (μ k))
    (hn : ∀ k, n k ≠ 0) (harea : ∀ k, area k ≠ 0)
    (E I a : ℝ) (ha : a ≠ 0)
    (hexact : ∀ k, ∀ᵐ x ∂μ k, logDet k x = area k * E + logZ k x)
    (hratio : Tendsto (fun k => area k / n k) atTop (𝓝 a))
    (hselberg : Tendsto (fun k => ∫ x, |logZ k x / n k + I| ∂μ k)
      atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, |logDet k x / area k - (E - I / a)| ∂μ k)
      atTop (𝓝 0) := by
  have h := l1_div_deterministic_tendsto μ (fun k x => logZ k x / n k)
    (fun k => area k / n k) hZ (b := -I) ha hratio (by simpa using hselberg)
  apply h.congr
  intro k
  apply integral_congr_ae
  filter_upwards [hexact k] with x hx
  rw [geometric_determinant_normalized_identity (logDet k x) (logZ k x)
    (area k) (n k) E I a (hn k) (harea k) hx]

end WP.Spectral
