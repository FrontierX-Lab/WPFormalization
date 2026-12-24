import Mathlib

/-!
The count-matching step in v5, source appO1-fixed-window-proofs.tex,
proof of Theorem 19.1. These are internal transfer lemmas: no pants moment,
spectral mean, min–max comparison, or actual WP limit is assumed proved here.
The random variables may live on different spaces for different indices.
-/

noncomputable section

namespace WP.Spectral

open Filter MeasureTheory
open scoped Topology

universe u

/-- Exact identity behind matching a lower trial-state count with the
spectral count. The deficit is the positive part of `b - a`. -/
theorem abs_sub_eq_difference_add_deficit (a b : ℝ) :
    |a - b| = a - b + 2 * max (b - a) 0 := by
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring

/-- Integration keeps the signed mean difference; bounding both sides by
absolute mean errors prematurely would lose the paper's matching argument. -/
theorem integral_abs_sub_eq_difference_add_deficit
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → ℝ} (hA : Integrable A μ) (hB : Integrable B μ) :
    (∫ x, |A x - B x| ∂μ) =
      (∫ x, A x ∂μ) - (∫ x, B x ∂μ) +
        2 * ∫ x, max (B x - A x) 0 ∂μ := by
  simpa only [Pi.sub_apply, NegPart.negPart, neg_sub, integral_sub hA hB,
    add_comm] using integral_abs_eq_two_mul_integral_negPart_add_integral (hA.sub hB)

/-- Equal limiting means and a vanishing one-sided deficit imply L¹
closeness. The paper must supply both limiting inputs on the actual spaces. -/
theorem l1_distance_tendsto_zero_of_matching_means
    {Ω : ℕ → Type u} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) (A B : ∀ k, Ω k → ℝ)
    (hA : ∀ k, Integrable (A k) (μ k))
    (hB : ∀ k, Integrable (B k) (μ k))
    {m : ℝ}
    (hmeanA : Tendsto (fun k => ∫ x, A k x ∂μ k) atTop (𝓝 m))
    (hmeanB : Tendsto (fun k => ∫ x, B k x ∂μ k) atTop (𝓝 m))
    (hdef : Tendsto (fun k => ∫ x, max (B k x - A k x) 0 ∂μ k)
      atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, |A k x - B k x| ∂μ k) atTop (𝓝 0) := by
  have h := (hmeanA.sub hmeanB).add (hdef.const_mul 2)
  simp only [sub_self, mul_zero, add_zero] at h
  exact h.congr (fun k =>
    (integral_abs_sub_eq_difference_add_deficit (hA k) (hB k)).symm)

/-- For a positive deterministic count scale the exact same formula holds
after dividing all expectations by that scale. -/
theorem normalized_integral_abs_sub_eq
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {N Z : Ω → ℝ} (hN : Integrable N μ) (hZ : Integrable Z μ)
    (d : ℝ) (hd : 0 < d) :
    (∫ x, |N x / d - Z x / d| ∂μ) =
      ((∫ x, N x ∂μ) - (∫ x, Z x ∂μ)) / d +
        2 * (∫ x, max (Z x - N x) 0 ∂μ) / d := by
  simp_rw [← sub_div, abs_div, abs_of_pos hd]
  rw [integral_div, integral_abs_sub_eq_difference_add_deficit hN hZ, add_div,
    mul_div_assoc]

/-- The last step of the fixed-window count argument: transfer the trial
count's L¹ limit to the spectral count on varying probability spaces. -/
theorem l1_limit_of_matching_means_and_deficit
    {Ω : ℕ → Type u} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (A B : ∀ k, Ω k → ℝ)
    (hA : ∀ k, Integrable (A k) (μ k))
    (hB : ∀ k, Integrable (B k) (μ k))
    {m : ℝ}
    (hmeanA : Tendsto (fun k => ∫ x, A k x ∂μ k) atTop (𝓝 m))
    (hmeanB : Tendsto (fun k => ∫ x, B k x ∂μ k) atTop (𝓝 m))
    (hdef : Tendsto (fun k => ∫ x, max (B k x - A k x) 0 ∂μ k)
      atTop (𝓝 0))
    (htrial : Tendsto (fun k => ∫ x, |B k x - m| ∂μ k) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, |A k x - m| ∂μ k) atTop (𝓝 0) := by
  have hdist := l1_distance_tendsto_zero_of_matching_means μ A B hA hB
    hmeanA hmeanB hdef
  apply squeeze_zero (fun k => integral_nonneg (fun _ => abs_nonneg _)) _
    (by simpa using hdist.add htrial)
  intro k
  calc
    (∫ x, |A k x - m| ∂μ k) ≤
        ∫ x, |A k x - B k x| + |B k x - m| ∂μ k := by
      apply integral_mono ((hA k).sub (integrable_const m)).abs
        (((hA k).sub (hB k)).abs.add ((hB k).sub (integrable_const m)).abs)
      intro x
      exact abs_sub_le (A k x) (B k x) m
    _ = (∫ x, |A k x - B k x| ∂μ k) + (∫ x, |B k x - m| ∂μ k) :=
      integral_add ((hA k).sub (hB k)).abs ((hB k).sub (integrable_const m)).abs

end WP.Spectral
