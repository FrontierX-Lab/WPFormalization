import Papers.WP.Proof.Intersection.TwoPointWeights

noncomputable section
namespace WP
open Polynomial
local notation "Z" => (Polynomial.X : Polynomial ℝ)

lemma twoPointGenusDenominator_ne_zero (g : ℕ) (hg : 1 ≤ g) :
    twoPointGenusDenominator g ≠ 0 := by
  have hr : (1:ℝ) ≤ g := by exact_mod_cast hg
  unfold twoPointGenusDenominator
  exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)

/-- The exact source inherited from the one-point splitting term. -/
def twoPointNormalizedSource (g k : ℕ) : ℝ :=
  twoPointNatWeight g k * ((1+Z^3)^g).coeff (k+1)

/-- The weighted actual two-point recurrence, equivalent to Zograf Eq.(6). -/
theorem normalizedTwoPoint_recurrence (P : PsiTheory) (g k : ℕ) (hg : 2 ≤ g)
    (hk : k ≤ 3*g-4) :
    (6*(g:ℝ)-1-2*k)*normalizedTwoPoint P g ((k:ℤ)+1) =
      (2*(g:ℝ)-3-2*k)*normalizedTwoPoint P g k +
      (4*(g:ℝ)/twoPointGenusDenominator g)*
        (twoPointLowerFactor g k 0 * normalizedTwoPoint P (g-1) k +
        3*twoPointLowerFactor g k 1 * normalizedTwoPoint P (g-1) ((k:ℤ)-1) +
        3*twoPointLowerFactor g k 2 * normalizedTwoPoint P (g-1) ((k:ℤ)-2) +
        twoPointLowerFactor g k 3 * normalizedTwoPoint P (g-1) ((k:ℤ)-3)) +
      twoPointNormalizedSource g k := by
  have h := twoPointCoefficient_recurrence P g k hg
  have h0 := twoPointNatWeight_lower_coefficient P g k 0 hg hk (by omega)
  have h1 := twoPointNatWeight_lower_coefficient P g k 1 hg hk (by omega)
  have h2 := twoPointNatWeight_lower_coefficient P g k 2 hg hk (by omega)
  have h3 := twoPointNatWeight_lower_coefficient P g k 3 hg hk (by omega)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero] at h0 h1 h2 h3
  have hs := twoPointNatWeight_succ g k (by omega) (by omega)
  have hD := twoPointGenusDenominator_ne_zero g (by omega)
  rw [show (k:ℤ)+1=((k+1:ℕ):ℤ) by omega, normalizedTwoPoint_nat P g (k+1) (by omega),
    normalizedTwoPoint_nat P g k (by omega)]
  unfold twoPointNormalizedSource
  simp only [Nat.cast_add, Nat.cast_one]
  apply (mul_left_cancel₀ hD)
  field_simp [hD]
  linear_combination twoPointGenusDenominator g * twoPointNatWeight g k * h -
    twoPointGenusDenominator g * twoPointCoefficient P g ((k:ℤ)+1) * hs +
    4*(g:ℝ)*(h0+3*h1+3*h2+h3)

end WP
