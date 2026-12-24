import Papers.WP.Proof.Analysis.V5Foundations.EntireOrder.MaximumModulusOrderBounds
import Papers.WP.Proof.Analysis.V5Foundations.EntireOrder.ActualKernelNegativeGrowth
import Papers.WP.Proof.Analysis.V5Foundations.InitialHCanonicalProduct
/-! Complete original entire-order assertion, for the actual derivative and
literal integral kernels. No zero/product or order theorem is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsEntireOrderProof
open WP WP.Analysis Set Filter WP.V5.Task2.Foundations
open scoped Topology

lemma sqrt_exponential_prefactor_eventually (c d:ℝ) (hc:0 < c) (hd:0 < d) :
    ∀ᶠ R:ℝ in atTop,Real.exp ((d/2)*Real.sqrt R) ≤ c*Real.exp (d*Real.sqrt R) := by
  have he : ∀ᶠ R:ℝ in atTop,-2*Real.log c/d ≤ Real.sqrt R :=
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [he] with R hR
  rw [← Real.exp_log hc,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh := (div_le_iff₀ hd).mp hR
  nlinarith

lemma sqrt_quarter (R:ℝ) (hR:0 ≤ R) : Real.sqrt (R/4)=Real.sqrt R/2 := by
  rw [Real.sqrt_div hR]
  norm_num

lemma actual_derivX_order_half : entireOrder (deriv X)=1/2 := by
  apply entireOrder_half_of_sqrt_bounds (deriv X)
    (by simpa only [iteratedDeriv_one] using iteratedDeriv_X_differentiable 1)
    1 2 (1/2) (by norm_num) (by norm_num) (by norm_num)
    (by intro z;simpa only [one_mul] using derivX_norm_growth z)
  filter_upwards [sqrt_exponential_prefactor_eventually (1/2) 1 (by norm_num) (by norm_num),
    eventually_ge_atTop (0:ℝ)] with R he hR
  have ha := a_negative_exp_lower R hR
  have hn : a (-R) ≤ ‖deriv X (-(R:ℂ))‖ := by
    have h := Complex.re_le_norm (deriv X ((-R:ℝ):ℂ))
    simpa only [Complex.ofReal_neg,a] using h
  simp only [one_mul] at he
  exact he.trans (by nlinarith [ha.trans hn])

lemma actual_H0_order_half : entireOrder (H 0)=1/2 := by
  apply entireOrder_half_of_sqrt_bounds (H 0) (H_differentiable 0)
    3 2 (1/4) (by norm_num) (by norm_num) (by norm_num)
    WP.V5.FoundationsInitialHProof.initial_h_norm_growth
  filter_upwards [sqrt_exponential_prefactor_eventually (3/128) (1/2) (by norm_num) (by norm_num),
    eventually_ge_atTop (0:ℝ)] with R he hR
  have hh := H0_negative_exp_lower R hR
  rw [sqrt_quarter R hR] at hh
  have hn := Complex.re_le_norm (H 0 (-(R:ℂ)))
  have he' : Real.exp ((1/4)*Real.sqrt R) ≤ (3/128)*Real.exp (Real.sqrt R/2) := by
    convert he using 1 <;> congr 1 <;> ring
  exact he'.trans (hh.trans hn)

lemma actual_K_order_half (Y:ℝ) (hY:Y∈Ico (0:ℝ) y₀) : entireOrder (K Y)=1/2 := by
  apply entireOrder_half_of_sqrt_bounds (K Y) (K_differentiable Y)
    (Real.exp (2*Real.sqrt Y)) 2 (1/4) (Real.exp_pos _) (by norm_num) (by norm_num)
    (K_norm_growth Y hY.1)
  filter_upwards [sqrt_exponential_prefactor_eventually (1/4) (1/2) (by norm_num) (by norm_num),
    eventually_ge_atTop (max (0:ℝ) (8*Y))] with R he hR
  have hRp := (le_max_left (0:ℝ) (8*Y)).trans hR
  have hRY := (le_max_right (0:ℝ) (8*Y)).trans hR
  have hh := K_negative_exp_lower Y R hY.2 hRp hRY
  rw [sqrt_quarter R hRp] at hh
  have hn := Complex.re_le_norm (K Y (-(R:ℂ)))
  have he' : Real.exp ((1/4)*Real.sqrt R) ≤ (1/4)*Real.exp (Real.sqrt R/2) := by
    convert he using 1 <;> congr 1 <;> ring
  exact he'.trans (by nlinarith [hh.trans hn])

theorem actual_kernel_entire_order_proved :
    entireOrder (deriv X)=1/2 ∧ entireOrder (H 0)=1/2 ∧
      ∀ Y∈Ico (0:ℝ) y₀,entireOrder (K Y)=1/2 :=
  ⟨actual_derivX_order_half,actual_H0_order_half,actual_K_order_half⟩

end WP.V5.FoundationsEntireOrderProof
