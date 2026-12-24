import Papers.WP.Proof.Local.FiniteFactorial.OrderedTuples

/-! Ordered-tuple factorial inversion before taking any expectation. -/

noncomputable section
open Set MeasureTheory
open scoped BigOperators
universe u
namespace WP.V5.Local.Factorial.InversionProof
open WP.V5.Local.Factorial
variable {α : Type u} [DecidableEq α]

theorem weighted_forwardDifference_sum (F : Configuration α → ℝ)
    (s : Finset α) (j : ℕ) :
    (j.factorial : ℝ)⁻¹ *
      (∑ t : OrderedTuple s j, forwardDifference F j (fun i => (t.val i).val)) =
        ∑ v ∈ s.powersetCard j, subsetDifference F v := by
  have h : (∑ t : OrderedTuple s j,
      forwardDifference F j (fun i => (t.val i).val)) =
      (∑ t : OrderedTuple s j, subsetDifference F (tupleRange t)) := by
    apply Finset.sum_congr rfl
    intro t _
    exact forwardDifference_eq_subsetDifference F j _
      (Subtype.val_injective.comp t.property)
  rw [h, sum_orderedTuples, ← mul_assoc]
  have hj : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  rw [inv_mul_cancel₀ hj, one_mul]

theorem deterministic_factorial_inversion (F : Configuration α → ℝ)
    (q : Configuration α) (M : ℕ) (hM : q.atoms.card ≤ M) :
    F q = F emptyConfiguration +
      ∑ j ∈ Finset.Icc 1 M, (j.factorial : ℝ)⁻¹ *
        ∑ t : OrderedTuple q.atoms j,
          forwardDifference F j (fun i => (t.val i).val) := by
  classical
  simp_rw [weighted_forwardDifference_sum]
  have hextend : (∑ j ∈ Finset.range (M + 1),
      ∑ v ∈ q.atoms.powersetCard j, subsetDifference F v) = F q := by
    calc
      _ = ∑ j ∈ Finset.range (q.atoms.card + 1),
          ∑ v ∈ q.atoms.powersetCard j, subsetDifference F v := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j hj hj'
        have hjc : q.atoms.card < j := by
          have := Finset.mem_range.mp hj
          have := Finset.mem_range.not.mp hj'
          omega
        rw [Finset.powersetCard_eq_empty.mpr hjc, Finset.sum_empty]
      _ = ∑ v ∈ q.atoms.powerset, subsetDifference F v :=
        (Finset.sum_powerset _ _).symm
      _ = F q := sum_subsetDifference F q.atoms
  have hr : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hr, Finset.sum_insert (by simp)] at hextend
  simpa [subsetDifference, emptyConfiguration] using hextend.symm

end WP.V5.Local.Factorial.InversionProof
