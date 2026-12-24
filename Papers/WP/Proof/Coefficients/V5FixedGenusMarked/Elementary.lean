import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.FixedGenusMarked
open Filter
open scoped Topology BigOperators

lemma inverse_succ_tendsto_zero :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_mono (fun j => by linarith)
    (tendsto_natCast_atTop_atTop (R := ℝ))

lemma shifted_index_ratio_tendsto (p : ℕ) :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1 + p) / ((j : ℝ) + 1)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add
    (inverse_succ_tendsto_zero.const_mul (p : ℝ))
  simp only [mul_zero, add_zero] at h
  convert h using 1
  funext j
  field_simp

lemma shifted_power_ratio_tendsto (p : ℕ) (β : ℝ) :
    Tendsto (fun j : ℕ => Real.rpow (((j : ℝ) + 1 + p) / ((j : ℝ) + 1)) β)
      atTop (𝓝 1) := by
  simpa only [Real.rpow_eq_pow, Function.comp_def, Real.one_rpow] using
    (Real.continuousAt_rpow_const 1 β (Or.inl one_ne_zero)).tendsto.comp
      (shifted_index_ratio_tendsto p)

lemma factorial_ratio_product (j p : ℕ) :
    ((j + p).factorial : ℝ) / ((j.factorial : ℝ) * ((j : ℝ) + 1)^p) =
      ∏ i ∈ Finset.range p, (((j : ℝ) + 1 + i) / ((j : ℝ) + 1)) := by
  rw [← Nat.factorial_mul_ascFactorial, Nat.cast_mul,
    Nat.ascFactorial_eq_prod_range, Nat.cast_prod, Finset.prod_div_distrib]
  simp only [Nat.cast_add, Nat.cast_one, Finset.prod_const, Finset.card_range]
  field_simp

lemma factorial_ratio_tendsto (p : ℕ) :
    Tendsto (fun j : ℕ =>
      ((j + p).factorial : ℝ) / ((j.factorial : ℝ) * ((j : ℝ) + 1)^p))
      atTop (𝓝 1) := by
  simp_rw [factorial_ratio_product]
  simpa only [Finset.prod_const_one] using
    tendsto_finsetProd (Finset.range p) (fun i _ => shifted_index_ratio_tendsto i)

end WP.V5.Stage1.FixedGenusMarked
