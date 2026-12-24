import Papers.WP.Proof.Spectral.Huang.LocalRecords.RetainedKernelExpansion
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.BigOperators

noncomputable section
set_option autoImplicit false
universe u v

namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup Polynomial Finset

/-- The canonical prefactor has the same factorial denominator and physical
volumes at every ambient cusp count. Its only varying factor is the falling
factorial, which makes unavailable records vanish at those integer counts. -/
def recordPrefactorCuspPolynomial {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    {k : ℕ} {p : CarrierPattern k} {h a R : ℕ} (r : RetainedRecord p h a R)
    (x : Fin k → ℝ) : Polynomial ℝ :=
  C (((a.factorial : ℝ) * ∏ B : p.Block, ((r.val.cusps B).factorial : ℝ))⁻¹ *
     wpVolume G h (a + k) (carrierBoundaryLengths a x) *
        ∏ B ∈ univ.erase r.val.star, smallVolume G r B x) *
    descPochhammer ℝ (r.val.outside a)

theorem recordPrefactorCuspPolynomial_eval {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    {k : ℕ} {p : CarrierPattern k} {h a R : ℕ} (r : RetainedRecord p h a R)
    (x : Fin k → ℝ) (n : ℕ) :
    (recordPrefactorCuspPolynomial G r x).eval (n : ℝ) = recordPrefactor G r n x := by
  rw [recordPrefactorCuspPolynomial, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    recordPrefactor, div_eq_mul_inv]
  ring

/-- Huang (3.62) on the literal existing retained records. Each shifted
large-component coefficient is assumed to have its own fixed-order polynomial
extension. The genus-independent kernel sum introduces at most one further
cusp degree and agrees at every n, including counts below the record budget. -/
theorem retainedKernelCoefficient_cusp_polynomial_of_shifted {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) {k : ℕ} (p : CarrierPattern k)
    (h a R j : ℕ) (hst : 3 ≤ 2 * h + a + k) (x : Fin k → ℝ)
    (hShifted : ∀ r : RetainedRecord p h a R, r.val.deficit h a ≤ j →
      ∃ q : Polynomial ℝ, q.natDegree ≤ j - r.val.deficit h a ∧
        ∀ n : ℕ, r.val.outside a ≤ n → q.eval (n : ℝ) =
          localShiftedCoefficient G n (r.val.shift h) (r.val.deficit h a) (n - r.val.outside a)
            r.val.star.val.card (blockLengths r.val.star x) (j - r.val.deficit h a)) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ j + 1 ∧ ∀ n : ℕ,
      q.eval (n : ℝ) = retainedKernelCoefficient G p n h a R j x := by
  classical
  have hExtended (r : RetainedRecord p h a R) : ∃ q : Polynomial ℝ,
      q.natDegree ≤ j - r.val.deficit h a ∧ ∀ n : ℕ, r.val.outside a ≤ n →
        q.eval (n : ℝ) = if r.val.deficit h a ≤ j then
          localShiftedCoefficient G n (r.val.shift h) (r.val.deficit h a) (n - r.val.outside a)
            r.val.star.val.card (blockLengths r.val.star x) (j - r.val.deficit h a) else 0 := by
    by_cases hd : r.val.deficit h a ≤ j
    · simpa only [ite_eq_left hd] using hShifted r hd
    · exact ⟨0, by simp, by simp only [eval_zero, ite_eq_right hd, implies_true]⟩
  choose q hq hqe using hExtended
  let term (r : RetainedRecord p h a R) : Polynomial ℝ :=
    if r.val.deficit h a ≤ j then
      C (p.jacobian x * ((8 * Real.pi ^ 2) ^ (r.val.deficit h a))⁻¹) *
        (recordPrefactorCuspPolynomial G r x * q r) else 0
  refine ⟨∑ r, term r, natDegree_sum_le_of_forall_le _ _ ?_, ?_⟩
  · intro r _
    by_cases hd : r.val.deficit h a ≤ j
    · simp only [term, ite_eq_left hd]
      have hPref : (recordPrefactorCuspPolynomial G r x).natDegree ≤ r.val.outside a := by
        unfold recordPrefactorCuspPolynomial
        exact natDegree_mul_le.trans (by simp only [natDegree_C, descPochhammer_natDegree, zero_add, le_refl])
      have hm := (natDegree_mul_le (p := recordPrefactorCuspPolynomial G r x)
        (q := q r)).trans (Nat.add_le_add hPref (hq r))
      have hb := record_shift_outside_budget r hst
      exact (natDegree_mul_le.trans (by simpa only [natDegree_C, zero_add] using hm)).trans
        (by omega)
    · simp [term, hd]
  · intro n
    rw [eval_finsetSum, retainedKernelCoefficient]
    let available : Finset (RetainedRecord p h a R) := univ.filter fun r => r.val.outside a ≤ n
    have hfilter (r : RetainedRecord p h a R) : r ∈ available ↔ r.val.outside a ≤ n := by
      simp [available]
    let actual (r : RetainedRecord p h a R) : ℝ :=
      p.jacobian x * recordPrefactor G r n x *
        (if r.val.deficit h a ≤ j then ((8 * Real.pi ^ 2) ^ (r.val.deficit h a))⁻¹ *
          localShiftedCoefficient G n (r.val.shift h) (r.val.deficit h a) (n-r.val.outside a)
            r.val.star.val.card (blockLengths r.val.star x) (j-r.val.deficit h a) else 0)
    change (∑ r, (term r).eval (n : ℝ)) =
      ∑ r : {r : RetainedRecord p h a R // r.val.outside a ≤ n}, actual r.val
    rw [← sum_subtype available hfilter actual, sum_filter]
    apply sum_congr rfl
    intro r _
    by_cases ha : r.val.outside a ≤ n
    · simp only [ite_eq_left ha]
      by_cases hd : r.val.deficit h a ≤ j
      · have he := hqe r n ha
        simp only [ite_eq_left hd] at he
        simp only [term, actual, ite_eq_left hd, eval_mul, eval_C, recordPrefactorCuspPolynomial_eval, he]
        ring
      · simp [term, actual, hd]
    · have hn : n < r.val.outside a := Nat.lt_of_not_ge ha
      simp only [ite_eq_right ha, term]
      split_ifs with hd
      · rw [eval_mul, eval_mul, recordPrefactorCuspPolynomial, eval_mul,
          descPochhammer_eval_coe_nat_of_lt (R := ℝ) hn, mul_zero, zero_mul, mul_zero]
      · exact eval_zero

end WP.V5.Spectral.RetainedProof
