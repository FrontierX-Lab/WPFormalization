import Papers.WP.Proof.Coefficients.V5GraphCoefficient.Products

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.GraphCoefficient
open Set
open scoped BigOperators

lemma product_real_positive (P : PsiTheory) {b : ℕ} (p a : Fin b → ℕ)
    (hp : ∀ i, 1 ≤ p i) (x : ℝ) (hx : x ∈ Ioo 0 xCritical) :
    0 < (exteriorProduct P p a (x : ℂ)).re := by
  have he : exteriorProduct P p a (x : ℂ) =
      Complex.ofReal (∏ i, (iteratedDeriv (p i) (Phi P (a i)) (x : ℂ)).re) := by
    rw [exteriorProduct,Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using
        PositiveConvolution.Phi_iteratedDeriv_real P (a i) (p i) x (by simpa only [abs_of_pos hx.1] using hx.2)
  rw [he,Complex.ofReal_re]
  exact Finset.prod_pos (fun i _ => marked_real_positive P (a i) (p i) (hp i) x hx)

lemma mass_ratio_bound (σ c C A B : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 < B)
    (hnum : σ*A ≤ C) (hden : c ≤ σ*B) : A/B ≤ C/c := by
  apply (div_le_div_iff₀ hB hc).mpr
  calc
    A*c ≤ A*(σ*B) := mul_le_mul_of_nonneg_left hden hA
    _ = (σ*A)*B := by ring
    _ ≤ C*B := mul_le_mul_of_nonneg_right hnum hB.le

/-- Preserve the negative exponent when the carrier inherits zero cusps. -/
lemma index_power_identity (x : ℝ) (hx : x ≠ 0) (n a₀ : ℕ) (hn : 1 ≤ n) (ha : a₀ ≤ n) :
    x^(n - 1) / x^(n - a₀) = x^((a₀ : ℤ) - 1) := by
  calc
    _ = x^(((n - 1 : ℕ) : ℤ) - ((n - a₀ : ℕ) : ℤ)) := by
      rw [zpow_sub₀ hx,zpow_natCast,zpow_natCast]
    _ = _ := by
      congr 1
      rw [Nat.cast_sub hn,Nat.cast_sub ha]
      norm_num

lemma normalized_coefficient_ratio (A B X Y x : ℝ) (j m : ℕ)
    (hB : B ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) (hx : x ≠ 0) :
    A/B = ((A*x^j/X)/(B*x^m/Y)) * (x^m/x^j) * (X/Y) := by
  field_simp

end WP.V5.Stage1.GraphCoefficient
