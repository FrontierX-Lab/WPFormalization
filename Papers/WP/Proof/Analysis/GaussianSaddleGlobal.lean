import Papers.WP.Proof.Analysis.GaussianSaddleCircle

/-! Extend the local symmetric estimate to the tails by a Gaussian bound. -/

noncomputable section
set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology
namespace WP.Analysis

theorem saddle_global_even {A R : ℂ → ℂ} {F G : ℝ → ℂ} {s r δ B γ : ℝ}
    (hδ : 0 < δ) (hr : δ ≤ r) (hB : 0 ≤ B) (hA : ‖A 0‖ ≤ B)
    (hF : ∀ t, ‖F t‖ ≤ B * Real.exp (-γ * t ^ 2))
    (hG : ∀ t, ‖G t‖ ≤ B * Real.exp (-γ * t ^ 2))
    (hf : ∀ t : ℝ, |t / s| ≤ δ → F t = saddleProfile A R t (t / s : ℝ))
    (hg : ∀ t, G t = saddleProfile A R t 0)
    (hl : ∀ t u : ℝ, |u| ≤ r / 2 →
      ‖saddleProfile A R t u + saddleProfile A R t (-u) -
        (saddleProfile A R t 0 + saddleProfile A R t 0)‖ ≤
        4 * ((‖A 0‖ + 1) * Real.exp (-γ * t ^ 2)) * (|u| / r) ^ 2)
    (hd : δ ≤ r / 2) (t : ℝ) :
    ‖F t + F (-t) - (G t + G t)‖ ≤
      4 * (B + 1) / δ ^ 2 / s ^ 2 * (t ^ 2 * Real.exp (-γ * t ^ 2)) := by
  rw [show 4 * (B + 1) / δ ^ 2 / s ^ 2 * (t ^ 2 * Real.exp (-γ * t ^ 2)) =
      4 * ((B + 1) * Real.exp (-γ * t ^ 2)) * (|t / s| / δ) ^ 2 by
    rw [div_pow, sq_abs, div_pow]
    ring]
  by_cases ht : |t / s| ≤ δ
  · have ht' : |(-t) / s| ≤ δ := by simpa only [neg_div,abs_neg] using ht
    rw [hf _ ht,hf _ ht',hg,neg_div,Complex.ofReal_neg]
    have he (z : ℂ) : saddleProfile A R (-t) z = saddleProfile A R t z := by
      simp only [saddleProfile,Complex.ofReal_neg,neg_sq]
    rw [he]
    refine (hl t _ (ht.trans hd)).trans ?_
    have hu := div_le_div_of_nonneg_left (abs_nonneg (t / s)) hδ hr
    have hr' := hδ.trans_le hr
    gcongr
  have ht' : 1 ≤ (|t / s| / δ) ^ 2 :=
    one_le_pow₀ ((one_le_div hδ).mpr (le_of_not_ge ht))
  have hn := hF (-t)
  rw [neg_sq] at hn
  apply le_trans _ (le_mul_of_one_le_right (by positivity) ht')
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_
  linarith [hF t,hG t,Real.exp_pos (-γ * t ^ 2)]

end WP.Analysis
