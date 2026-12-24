import Papers.WP.Proof.Intersection.TwoPointDifferenceRecurrence
import Papers.WP.Proof.Intersection.ZografSourceBridge

/-! The all-genus two-point comparison for the original numerical PsiTheory.
Its only deferred input is the independently registered first KdV theorem.
No actual geometric realization of PsiTheory is asserted here. -/
noncomputable section
namespace WP

lemma normalizedTwoPointDifference_recurrence (P : PsiTheory) (g k : ℕ)
    (hg : 2 ≤ g) (hk : 2*(k+2) ≤ 3*g-1) :
    (6*(g:ℝ)-3-2*k)*normalizedTwoPointDifference P g ((k+1:ℕ):ℤ) =
      zografRecurrenceRHS (normalizedTwoPointDifference P) g k := by
  have h := normalizedTwoPointDifference_recurrence_source P g k hg hk
  -- The exact source simplification is supplied by ZografSourceBridge.
  unfold zografRecurrenceRHS
  rw [twoPointNormalizedSource_difference g k hg hk] at h
  exact h

lemma normalizedTwoPointDifference_sum_nonpos (P : PsiTheory) (g k : ℕ)
    (hg : 1 ≤ g) (hk : 2*k ≤ 3*g-1) :
    ∑ i ∈ Finset.range k, normalizedTwoPointDifference P g (i:ℤ) ≤ 0 := by
  apply zografDifference_row_sum_nonpos (normalizedTwoPointDifference P)
    (fun g hg => normalizedTwoPointDifference_neg_one P g hg)
    (fun g _ i hi => normalizedTwoPointDifference_of_lt P g i hi)
    (fun g hg => normalizedTwoPointDifference_zero P g hg)
    (fun j hj => normalizedTwoPointDifference_center P (2*j) (3*j-1) (by omega) (by omega))
    (normalizedTwoPointDifference_recurrence P) g k hg hk

lemma normalizedTwoPoint_sum (P : PsiTheory) (g k : ℕ) (hg : 1 ≤ g) :
    normalizedTwoPoint P g k = 1 + ∑ i ∈ Finset.range k, normalizedTwoPointDifference P g (i:ℤ) := by
  induction k with
  | zero => simpa using normalizedTwoPoint_zero P g hg
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    simp only [normalizedTwoPointDifference, Nat.cast_add, Nat.cast_one]
    ring

lemma normalizedTwoPoint_le_one_half (P : PsiTheory) (g k : ℕ) (hg : 1 ≤ g)
    (hk : 2*k ≤ 3*g-1) : normalizedTwoPoint P g k ≤ 1 := by
  rw [normalizedTwoPoint_sum P g k hg]
  linarith [normalizedTwoPointDifference_sum_nonpos P g k hg hk]

lemma normalizedTwoPoint_le_one (P : PsiTheory) (g k : ℕ) (hg : 1 ≤ g)
    (hk : k ≤ 3*g-1) : normalizedTwoPoint P g k ≤ 1 := by
  by_cases hh : 2*k ≤ 3*g-1
  · exact normalizedTwoPoint_le_one_half P g k hg hh
  · rw [normalizedTwoPoint_symm P g k,
      show 3*(g:ℤ)-1-k=((3*g-1-k:ℕ):ℤ) by omega]
    exact normalizedTwoPoint_le_one_half P g (3*g-1-k) hg (by omega)

lemma pureC_twoPoint_normalized (P : PsiTheory) (g d₁ d₂ : ℕ) (hg : 1 ≤ g)
    (hd : d₁+d₂=3*g-1) :
    pureC P g [d₁,d₂] =
      (primitiveScale g 2 * (oddFactorial (3*g-1):ℝ) / twoPointScale g) *
        normalizedTwoPoint P g d₁ := by
  rw [pureC_signed]
  unfold signedPureC weighted doubleWeight normalizedTwoPoint twoPointCoefficient
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    List.prod_cons, List.prod_nil, Int.ofNat_eq_natCast, Int.toNat_natCast, mul_one]
  have hi : 3*(g:ℤ)-1-d₁=(d₂:ℤ) := by omega
  rw [hi, Int.toNat_natCast]
  have hD : (oddFactorial (3*g-1):ℝ) ≠ 0 := by exact_mod_cast oddFactorial_ne_zero (3*g-1)
  field_simp [hD, ne_of_gt (twoPointScale_pos g)]

/-- The exact original two-point comparison, reduced only to first KdV. -/
theorem two_point_from_kdv (P : PsiTheory) (g d₁ d₂ : ℕ) (hg : 1 ≤ g)
    (hd : d₁+d₂=3*g-1) :
    pureC P g [d₁,d₂] ≤ pureC P g [0,3*g-1] := by
  rw [pureC_twoPoint_normalized P g d₁ d₂ hg hd,
    pureC_twoPoint_normalized P g 0 (3*g-1) hg (by omega),
    Nat.cast_zero, normalizedTwoPoint_zero P g hg, mul_one]
  have hs : Stable g 2 := by unfold Stable; omega
  have hc : 0 ≤ primitiveScale g 2 * (oddFactorial (3*g-1):ℝ) / twoPointScale g :=
    div_nonneg (mul_nonneg (primitiveScale_pos g 2 hs).le (by positivity)) (twoPointScale_pos g).le
  exact (mul_le_mul_of_nonneg_left (normalizedTwoPoint_le_one P g d₁ hg (by omega)) hc).trans_eq (mul_one _)

end WP
