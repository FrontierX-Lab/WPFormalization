import Papers.WP.Proof.Intersection.TwoPointNormalizedRecurrence
import Papers.WP.Proof.Intersection.ZografUniqueness

noncomputable section
namespace WP

/-- Subtraction of adjacent actual recurrences produces Zograf's Eq.(8),
with the source still recorded as the difference of its genuine splitting terms. -/
theorem normalizedTwoPointDifference_recurrence_source (P : PsiTheory) (g k : ℕ)
    (hg : 2 ≤ g) (hk : 2*(k+2) ≤ 3*g-1) :
    (6*(g:ℝ)-3-2*k)*normalizedTwoPointDifference P g ((k+1:ℕ):ℤ) =
      (2*(g:ℝ)-3-2*k)*normalizedTwoPointDifference P g k +
      (4*(g:ℝ)/((6*g-1)*(6*g-3)*(6*g-5))) *
        ((2*(k:ℝ)+1)*(2*k-1)*(2*k-3)*normalizedTwoPointDifference P (g-1) ((k:ℤ)-3) +
         3*(2*(k:ℝ)+1)*(2*k-1)*(6*g-3-2*k)*normalizedTwoPointDifference P (g-1) ((k:ℤ)-2) +
         3*(2*(k:ℝ)+1)*(6*g-3-2*k)*(6*g-5-2*k)*normalizedTwoPointDifference P (g-1) ((k:ℤ)-1) +
         (6*(g:ℝ)-3-2*k)*(6*g-5-2*k)*(6*g-7-2*k)*normalizedTwoPointDifference P (g-1) k) +
      (twoPointNormalizedSource g (k+1)-twoPointNormalizedSource g k) := by
  have h0 := normalizedTwoPoint_recurrence P g k hg (by omega)
  have h1 := normalizedTwoPoint_recurrence P g (k+1) hg (by omega)
  simp only [twoPointLowerFactor, Nat.reduceEqDiff, ite_true, ite_false,
    twoPointGenusDenominator, Nat.cast_add, Nat.cast_one] at h0 h1
  unfold normalizedTwoPointDifference
  simp only [Nat.cast_add, Nat.cast_one]
  have hs₀ : (k:ℤ)+1-1=k := by ring
  have hs₁ : (k:ℤ)+1-2=(k:ℤ)-1 := by ring
  have hs₂ : (k:ℤ)+1-3=(k:ℤ)-2 := by ring
  have ht₀ : (k:ℤ)-1+1=k := by ring
  have ht₁ : (k:ℤ)-2+1=(k:ℤ)-1 := by ring
  have ht₂ : (k:ℤ)-3+1=(k:ℤ)-2 := by ring
  rw [hs₀,hs₁,hs₂] at h1
  rw [ht₀,ht₁,ht₂]
  linear_combination h1-h0

end WP
