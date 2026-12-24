import Papers.WP.Proof.Analysis.Painleve.Borel.NativeBorelRadius
import Papers.WP.Proof.Analysis.Painleve.Borel.SlitBorelContinuation
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The actual Borel function is unbounded on every terminal positive real
interval. This follows from proved coefficient signs and divergence, without
assuming any singular local form. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter
open scoped Topology

lemma nonnegative_powerSeries_not_bounded {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hna : ¬ Summable a) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun n : ℕ => a n * x ^ n) (f x)) :
    ¬ ∃ M : ℝ, ∀ᶠ x in 𝓝[<] (1 : ℝ), f x ≤ M := by
  rintro ⟨M, hM⟩
  apply hna
  apply summable_of_sum_le ha
  intro s
  have ht : Tendsto (fun x : ℝ => ∑ n ∈ s, a n * x ^ n) (𝓝[<] 1) (𝓝 (∑ n ∈ s, a n)) := by
    have hc : Continuous (fun x : ℝ => ∑ n ∈ s, a n * x ^ n) := by fun_prop
    simpa only [one_pow, mul_one] using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto ht
  filter_upwards [hM, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hMx hx
  exact (sum_le_hasSum s (fun n _ => mul_nonneg (ha n) (pow_nonneg hx.1.le n)) (hf x hx)).trans hMx

lemma nativeBorel_real_hasSum {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ => ‖(coefficient n : ℂ)‖ * x ^ n) (-(slitBorelH (x : ℂ)).re) := by
  have hnorm : ‖(x : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1] using hx.2
  rw [slitBorelH_eq_H hnorm]
  have hs := (Complex.hasSum_re (H_hasSum hnorm)).neg
  convert hs using 1
  funext n
  rw [Complex.norm_ratCast, abs_of_nonpos (by exact_mod_cast coefficient_nonpos n)]
  simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul]

/-- This prevents the singular coefficient from vanishing in any genuine
square-root decomposition of the same Borel function. -/
theorem slitBorelH_not_eventually_bounded_left_one :
    ¬ ∃ M : ℝ, ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), ‖slitBorelH (x : ℂ)‖ ≤ M := by
  rintro ⟨M, hM⟩
  apply nonnegative_powerSeries_not_bounded (fun n => norm_nonneg (coefficient n : ℂ))
    coefficient_norm_not_summable (fun _ hx => nativeBorel_real_hasSum hx)
  refine ⟨M, ?_⟩
  filter_upwards [hM] with x hx
  exact ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans hx

end WP.Analysis.PainleveBorel
