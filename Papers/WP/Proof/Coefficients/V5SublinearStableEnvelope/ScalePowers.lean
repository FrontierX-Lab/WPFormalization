import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.CompactScalars

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.SublinearEnvelope
open Set WP.V5.Stage1.StableEnvelope WP.TightSeparating

/-- Precisely the three scalar normalization factors of the literal envelope. -/
def scalePower (g p : ℕ) (x : ℝ) : ℝ :=
  (4 : ℝ)⁻¹^g * (sourceAction x)⁻¹^(complexity g p) *
    Real.rpow (sourceRho x) ((p : ℝ)/2)

lemma literalScale_eq_scalePower (g p : ℕ) (x : ℝ) :
    literalScale g p x = scalePower g p x * gammaWeight (complexity g p) := by
  unfold literalScale scalePower gammaWeight
  ring

lemma scalePower_eq_rpowers (g p : ℕ) (x : ℝ) :
    scalePower g p x = Real.rpow 4 (-(g : ℝ)) *
      Real.rpow (sourceAction x) (-(complexity g p : ℝ)) *
        Real.rpow (sourceRho x) ((p : ℝ)/2) := by
  simp only [scalePower,Real.rpow_eq_pow,Real.rpow_neg_natCast,zpow_neg,zpow_natCast,inv_pow]

/-- Exact product/parent power cancellation at ONE identical x. No estimates,
genus window or genus-series summation is used in this identity. -/
theorem scalePower_product_quotient {ι : Type*} (s : Finset ι)
    (gs ps : ι → ℕ) (g : ℕ) (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    (∏ i ∈ s, scalePower (gs i) (ps i) x) / scalePower g 1 x =
      Real.rpow 4 ((g : ℝ)-(∑ i ∈ s, (gs i : ℝ))) *
        Real.rpow (sourceAction x)
          ((complexity g 1 : ℝ)-(∑ i ∈ s, (complexity (gs i) (ps i) : ℝ))) *
        Real.rpow (sourceRho x) (((∑ i ∈ s, (ps i : ℝ))-1)/2) := by
  have hY := (inverseY_branch x hx).1
  have hS : 0 < sourceAction x := by rw [sourceAction_eq_Z];exact Analysis.marked_Z_pos _ hY
  have hR : 0 < sourceRho x := r_pos _ hY
  simp_rw [scalePower_eq_rpowers]
  simp only [Real.rpow_eq_pow]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    ←Real.rpow_sum_of_pos (by norm_num : (0 : ℝ)<4),
    ←Real.rpow_sum_of_pos hS,←Real.rpow_sum_of_pos hR]
  simp only [Finset.sum_neg_distrib,←Finset.sum_div,Nat.cast_one]
  rw [mul_div_mul_comm,mul_div_mul_comm]
  rw [←Real.rpow_sub (by norm_num : (0 : ℝ)<4),←Real.rpow_sub hS,←Real.rpow_sub hR]
  simp only [neg_sub_neg,←sub_div]

/-- A compact positive scalar and its reciprocal control signed real powers. -/
lemma rpow_le_nat_pow_of_bounds {z C e : ℝ} {N : ℕ}
    (hC : 1 ≤ C) (hz : C⁻¹ ≤ z ∧ z ≤ C)
    (he : -(N : ℝ) ≤ e ∧ e ≤ N) : Real.rpow z e ≤ C^N := by
  have hCp : 0 < C := by linarith
  have hzp : 0 < z := (inv_pos.mpr hCp).trans_le hz.1
  by_cases he0 : 0 ≤ e
  · calc
      _ ≤ Real.rpow C e := Real.rpow_le_rpow hzp.le hz.2 he0
      _ ≤ Real.rpow C (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hC he.2
      _ = _ := Real.rpow_natCast _ _
  · have hn : 0 ≤ -e := by linarith
    have hzi : z⁻¹ ≤ C := (inv_le_comm₀ hCp hzp).mp hz.1
    calc
      _ = Real.rpow z⁻¹ (-e) := by simpa only [Real.rpow_eq_pow,neg_neg] using Real.rpow_neg_eq_inv_rpow z (-e)
      _ ≤ Real.rpow C (-e) := Real.rpow_le_rpow (inv_nonneg.mpr hzp.le) hzi hn
      _ ≤ Real.rpow C (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hC (by linarith)
      _ = _ := Real.rpow_natCast _ _

end WP.V5.Stage1.SublinearEnvelope
