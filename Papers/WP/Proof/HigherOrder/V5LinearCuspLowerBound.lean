import Papers.WP.Proof.HigherOrder.V5ActualHighGenusRow
import Papers.WP.Proof.HigherOrder.DescentRemainderAlgebra
import Papers.WP.Proof.HigherOrder.DescentCoefficientBounds

/-! The true p=1 cusp is bounded away from zero in a linear window.
This is derived from the accepted D8 first-order theorem, not assumed. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma actual_one_cusp_linear_lower_bound (P : PsiTheory) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ M A a : ℝ, 2 * A ≤ M → 0 < a → a ≤ A →
      ∀ g L : ℕ, 1 ≤ L → Stable g 1 → 1 ≤ complexity g 1 →
      exponentialOrderScale M a 1 L / (complexity g 1 : ℝ) < δ →
      ∀ Y ∈ Icc (0 : ℝ) y₀, 1 / 2 ≤ cuspCorrection P g 1 Y := by
  obtain ⟨η, _c, C, _B, hη, _hη1, _hc, _hc1, hC, _hB, _henv, _hS, _hT, hfirst⟩ := linear_marking_and_order_ranges P
  let δ := min (1 / 2) (min η (1 / (4 * C)))
  have hδη : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hδC : δ ≤ 1 / (4 * C) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, by dsimp [δ]; positivity, min_le_left _ _, ?_⟩
  intro M A a hAM ha haA g L _hL hs hh hsmall Y hY
  have hh0 : (0 : ℝ) < complexity g 1 := by exact_mod_cast (show 0 < complexity g 1 by omega)
  have hM : 0 ≤ M := by linarith
  have hZ : (1 : ℝ) ≤ exponentialOrderScale M a 1 L := by simp only [exponentialOrderScale, Nat.cast_one, le_add_iff_nonneg_right]; positivity
  have h1h : 1 / (complexity g 1 : ℝ) < δ := (div_le_div_of_nonneg_right hZ hh0.le).trans_lt hsmall
  have hpη : (1 : ℝ) ≤ η * (complexity g 1 : ℝ) := by
    have hb := (div_lt_iff₀ hh0).mp h1h
    exact hb.le.trans (mul_le_mul_of_nonneg_right hδη hh0.le)
  have hb := (hfirst g 1 (by omega) hs (by simpa only [Nat.cast_one] using hpη) Y hY).1
  have hc : |cuspCorrection P g 1 Y - 1| ≤ C * (2 / (complexity g 1 : ℝ)) := by
    have hb' := (le_add_of_nonneg_right (abs_nonneg _)).trans hb
    simpa only [Nat.cast_one] using hb'.trans_eq (by ring)
  have hcap : C * (2 / (complexity g 1 : ℝ)) ≤ 1 / 2 := by
    have ht := mul_le_mul_of_nonneg_left (h1h.le.trans hδC) (show 0 ≤ 2 * C by positivity)
    have he : (2 * C) * (1 / (4 * C)) = 1 / 2 := by field_simp; ring
    rw [he] at ht
    convert ht using 1; ring
  have hn := neg_le_abs (cuspCorrection P g 1 Y - 1)
  linarith

lemma real_unit_shift_geometric_coeff (f : Series) (C B S c : ℝ) (hC : 0 ≤ C) (hB : 1 ≤ B)
    (hc : |c| ≤ 1) (L i : ℕ) (hi : i ≤ L) (hS : (L : ℝ) ≤ S)
    (hf : ∀ k : ℕ, k ≤ i → |PowerSeries.coeff k f| ≤ C * B ^ k * S ^ k) :
    |PowerSeries.coeff i (complexityShift c f)| ≤ 2 * C * (2 * B) ^ i * S ^ i := by
  have hb := complex_shift_single_weight_majorant (c : ℂ) S (ComplexCanonical.ofRealSeries f)
    (fun k => C * B ^ k) i L hi (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hc) hS
    (by intro k; positivity) (by intro k hk; simpa only [ComplexCanonical.ofRealSeries_coeff, Complex.norm_real, Real.norm_eq_abs] using hf k hk)
  change ‖PowerSeries.coeff i (ComplexCanonical.complexityShift (c : ℂ) (ComplexCanonical.ofRealSeries f))‖ ≤ _ at hb
  rw [← ComplexCanonical.ofRealSeries_complexityShift, ComplexCanonical.ofRealSeries_coeff, Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left (exp_geometric_convolution_bound C B hC hB i)
    (pow_nonneg ((Nat.cast_nonneg L).trans hS) i)).trans_eq (by ring))

#print axioms actual_one_cusp_linear_lower_bound
#print axioms real_unit_shift_geometric_coeff
end WP.HigherOrder.V5
