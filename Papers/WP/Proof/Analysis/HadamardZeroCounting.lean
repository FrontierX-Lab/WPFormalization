import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic

/-! Quantitative zero counting for entire functions of square-root exponential growth. -/
noncomputable section
namespace WP.Analysis
open Metric MeromorphicOn

/-- Jensen's inequality bounds any finite set of distinct simple zeros, with
no ordering assumption on the enumeration. -/
theorem simple_roots_card_le_jensen
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hzero : f 0 ≠ 0)
    (roots : ℕ → ℂ) (hinj : Function.Injective roots)
    (hroots : ∀ n, f (roots n) = 0) (hsimple : ∀ n, deriv f (roots n) ≠ 0)
    (r M : ℝ) (hr : 0 < r) (hM : 1 ≤ M)
    (hbound : ∀ z ∈ sphere (0 : ℂ) (2 * r), ‖f z‖ ≤ M)
    (s : Finset ℕ) (hs : ∀ n ∈ s, ‖roots n‖ ≤ r) :
    (s.card : ℝ) ≤ Real.log (M / ‖f 0‖) / Real.log 2 := by
  classical
  have han (R : ℝ) : AnalyticOnNhd ℂ f (closedBall 0 R) := fun z _ => hf.analyticAt z
  let D := divisor f (closedBall 0 r)
  have hfin : Function.HasFiniteSupport D := D.finiteSupport (isCompact_closedBall 0 r)
  have hone (n : ℕ) (hn : n ∈ s) : D (roots n) = 1 := by
    rw [(han r).divisor_apply (mem_closedBall_zero_iff.mpr (hs n hn)),
      (hf.analyticAt _).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (hroots n) (hsimple n)]
    simp
  have hsum : (∑ z ∈ s.image roots, D z) = (s.card : ℤ) := by
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    calc
      _ = ∑ _n ∈ s, (1 : ℤ) := Finset.sum_congr rfl hone
      _ = _ := by simp
  have hsub : s.image roots ⊆ hfin.toFinset := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    apply hfin.mem_toFinset.mpr
    change D (roots n) ≠ 0
    rw [hone n hn]
    norm_num
  have hcount : (s.card : ℤ) ≤ ∑ᶠ z, D z := by
    rw [finsum_eq_sum D hfin, ← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => (han r).divisor_nonneg z)
  have hj := (han |2 * r|).sum_divisor_le (r := r) (R := 2 * r)
    (by simpa [abs_of_pos hr]) (by rw [abs_of_pos hr, abs_of_pos (by positivity)]; linarith)
    hM hzero (by simpa [abs_of_pos (by positivity : 0 < 2 * r)] using hbound)
  have hc : (s.card : ℝ) ≤ ((∑ᶠ z, D z : ℤ) : ℝ) := by exact_mod_cast hcount
  have hratio : 2 * r / r = 2 := by field_simp
  change ((∑ᶠ u, divisor f (closedBall 0 |r|) u : ℤ) : ℝ) ≤ _ at hj
  rw [abs_of_pos hr, hratio] at hj
  exact hc.trans hj

/-- The exact original square-root growth assumption gives a uniform
`C sqrt r` count for every finite subset of the simple zeros in radius `r ≥ 1`.
The constant depends only on the growth data and the nonzero central value. -/
theorem sqrt_growth_simple_roots_count
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hzero : f 0 ≠ 0)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hgrowth : ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (B * Real.sqrt ‖z‖))
    (roots : ℕ → ℂ) (hinj : Function.Injective roots)
    (hroots : ∀ n, f (roots n) = 0) (hsimple : ∀ n, deriv f (roots n) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ s : Finset ℕ,
      (∀ n ∈ s, ‖roots n‖ ≤ r) → (s.card : ℝ) ≤ C * Real.sqrt r := by
  let D := |Real.log (A + 1) - Real.log ‖f 0‖|
  let C := (D + B * Real.sqrt 2) / Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 ≤ D := abs_nonneg _
  refine ⟨C, div_pos (by positivity) hlog, ?_⟩
  intro r hr s hs
  have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hsqr : 1 ≤ Real.sqrt r := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hr
  let M := (A + 1) * Real.exp (B * Real.sqrt (2 * r))
  have hM : 1 ≤ M := by
    have hexp : 1 ≤ Real.exp (B * Real.sqrt (2 * r)) := Real.one_le_exp (by positivity)
    dsimp [M]
    nlinarith
  have hbound : ∀ z ∈ sphere (0 : ℂ) (2 * r), ‖f z‖ ≤ M := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    calc
      ‖f z‖ ≤ A * Real.exp (B * Real.sqrt ‖z‖) := hgrowth z
      _ ≤ M := by rw [hz]; dsimp [M]; nlinarith [Real.exp_pos (B * Real.sqrt (2 * r))]
  have hc := simple_roots_card_le_jensen f hf hzero roots hinj hroots hsimple
    r M hrpos hM hbound s hs
  apply hc.trans
  have hnorm : 0 < ‖f 0‖ := norm_pos_iff.mpr hzero
  have hlogM : Real.log (M / ‖f 0‖) =
      Real.log (A + 1) - Real.log ‖f 0‖ + B * Real.sqrt 2 * Real.sqrt r := by
    rw [Real.log_div (by positivity : M ≠ 0) hnorm.ne',
      show Real.log M = Real.log (A + 1) + B * Real.sqrt (2 * r) by
        dsimp [M]
        rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp],
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hlogM]
  dsimp [C]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hlog.le
  have hsmall : Real.log (A + 1) - Real.log ‖f 0‖ ≤ D := le_abs_self _
  have hlarge : D ≤ D * Real.sqrt r := le_mul_of_one_le_right hD hsqr
  nlinarith

end WP.Analysis
