import Papers.WP.Proof.Intersection.ZografRecurrence

/-! Uniqueness of the two-correlator difference recursion on the half interval.
This is a generic recurrence theorem; its hypotheses must be instantiated by
the actual PsiTheory differences, not retained as a replacement external root. -/
noncomputable section
namespace WP
open scoped BigOperators

/-- The same concrete Eq.(8) RHS, applied to an arbitrary signed-index row. -/
def zografRecurrenceRHS (B : ℕ → ℤ → ℝ) (g k : ℕ) : ℝ :=
  (2*(g:ℝ)-3-2*k)*B g (k:ℤ) +
    (4*(g:ℝ)/((6*g-1)*(6*g-3)*(6*g-5))) *
      ((2*(k:ℝ)+1)*(2*k-1)*(2*k-3)*B (g-1) ((k:ℤ)-3) +
       3*(2*(k:ℝ)+1)*(2*k-1)*(6*g-3-2*k)*B (g-1) ((k:ℤ)-2) +
       3*(2*(k:ℝ)+1)*(6*g-3-2*k)*(6*g-5-2*k)*B (g-1) ((k:ℤ)-1) +
       (6*(g:ℝ)-3-2*k)*(6*g-5-2*k)*(6*g-7-2*k)*B (g-1) (k:ℤ)) +
    zografDifferenceSource g k

@[simp] lemma zografRecurrenceRHS_signed (g k : ℕ) :
    zografRecurrenceRHS zografDifferenceSigned g k = zografDifferenceRecurrenceRHS g k := by
  simp [zografRecurrenceRHS, zografDifferenceRecurrenceRHS]

variable (B : ℕ → ℤ → ℝ)
  (hneg_one : ∀ g : ℕ, 1 ≤ g → B g (-1) = 1)
  (hneg : ∀ g : ℕ, 1 ≤ g → ∀ i : ℤ, i < -1 → B g i = 0)
  (hzero : ∀ g : ℕ, 1 ≤ g → B g 0 = -2/(6*(g:ℝ)-1))
  (hcenter : ∀ j : ℕ, 1 ≤ j → B (2*j) ((3*j-1:ℕ):ℤ) = 0)
  (hrec : ∀ g k : ℕ, 2 ≤ g → 2*(k+2) ≤ 3*g-1 →
    (6*(g:ℝ)-3-2*k)*B g ((k+1:ℕ):ℤ) = zografRecurrenceRHS B g k)

include hneg_one hneg hzero hcenter hrec

/-- Uniqueness includes the single zero central difference in even genus.
This extra index makes lower-genus induction close without a full-row extension. -/
theorem zografDifference_unique :
    ∀ g : ℕ, 1 ≤ g → ∀ k : ℕ, 2*k ≤ 3*g-2 → B g (k:ℤ) = zografDifference g k := by
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
      intro hg k
      induction k using Nat.strong_induction_on with
      | h k ihk =>
          intro hk
          by_cases hhalf : 2*(k+1) ≤ 3*g-1
          · cases k with
            | zero => simpa using (hzero g hg).trans (zografDifference_zero g hg).symm
            | succ k =>
                have hg₂ : 2 ≤ g := by omega
                have hprevious : B g (k:ℤ) = zografDifference g k := ihk k (by omega) (by omega)
                have hlower (i : ℤ) (hi : i ≤ (k:ℤ)) :
                    B (g-1) i = zografDifferenceSigned (g-1) i := by
                  by_cases hnonneg : 0 ≤ i
                  · lift i to ℕ using hnonneg
                    rw [zografDifferenceSigned_nat]
                    apply ih (g-1) (by omega) (by omega)
                    omega
                  · by_cases he : i = -1
                    · rw [he, hneg_one (g-1) (by omega), zografDifferenceSigned_neg_one]
                    · rw [hneg (g-1) (by omega) i (by omega),
                        zografDifferenceSigned_of_lt (g-1) i (by omega)]
                have hrhs : zografRecurrenceRHS B g k = zografRecurrenceRHS zografDifferenceSigned g k := by
                  unfold zografRecurrenceRHS
                  rw [hprevious, hlower ((k:ℤ)-3) (by omega), hlower ((k:ℤ)-2) (by omega),
                    hlower ((k:ℤ)-1) (by omega), hlower (k:ℤ) le_rfl]
                  simp only [zografDifferenceSigned_nat]
                have ha := hrec g k hg₂ (by omega)
                rw [hrhs, zografRecurrenceRHS_signed] at ha
                have hz := zografDifference_recurrence g k hg₂ (by omega)
                have hgr : (2:ℝ) ≤ (g:ℝ) := by exact_mod_cast hg₂
                have hkr : 2*((k:ℝ)+2)+1 ≤ 3*(g:ℝ) := by
                  exact_mod_cast (show 2*(k+2)+1 ≤ 3*g by omega)
                have hcoef : 6*(g:ℝ)-3-2*k ≠ 0 := by linarith
                exact mul_left_cancel₀ hcoef (ha.trans hz.symm)
          · have hge : g=2*(g/2) := by omega
            have hke : k=3*(g/2)-1 := by omega
            have hj : 1 ≤ g/2 := by omega
            rw [hge, hke, hcenter (g/2) hj, zografDifference_even_center (g/2) hj]

/-- The finite sum bound follows from the actual factorial candidate and
recurrence uniqueness; it adds no estimate as a hypothesis. -/
theorem zografDifference_row_sum_nonpos (g k : ℕ) (hg : 1 ≤ g) (hk : 2*k ≤ 3*g-1) :
    ∑ i ∈ Finset.range k, B g (i:ℤ) ≤ 0 := by
  calc
    _ = ∑ i ∈ Finset.range k, zografDifference g i := by
      apply Finset.sum_congr rfl
      intro i hi
      apply zografDifference_unique B hneg_one hneg hzero hcenter hrec g hg i
      have hi' := Finset.mem_range.mp hi
      omega
    _ ≤ 0 := zografDifference_sum_nonpos g k hg hk

end WP

