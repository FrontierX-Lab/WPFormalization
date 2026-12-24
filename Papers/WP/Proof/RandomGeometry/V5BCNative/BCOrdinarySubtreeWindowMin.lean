import Papers.WP.Proof.RandomGeometry.V5BCNative.BCOrdinaryFiniteWordParsing

/-! While reading the suffix of a child, the intervening children, and
a proper prefix of the last child, the actual degree stack first reaches
its minimum on entering the last child. -/

set_option autoImplicit false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private theorem offspringIncrementSum_concat (x y : List ℕ) :
    offspringIncrementSum (x ++ y) = offspringIncrementSum x + offspringIncrementSum y := by
  simp only [offspringIncrementSum,List.map_append,List.sum_append]

/-- The later-child entry has the least pending count in the original
window. It includes any fixed outer pending slots and stays valid when
the first or intervening traversal is empty. -/
theorem readsOffspringWord_lastChildWindow_min
    {q k : ℕ} {first middle last : List ℕ}
    (hf : ReadsOffspringWord q first 0) (hm : ReadsOffspringWord k middle 0)
    (hl : ReadsOffspringWord 1 last 0) (outer j : ℕ) (hj : j < last.length) :
    let w := (first ++ middle) ++ last
    let r := (first ++ middle).length
    let a : ℤ := (q : ℤ) + k + 1 + outer
    a + offspringIncrementSum (w.take r) = (1 : ℤ) + outer ∧
      (∀ m < r, (1 : ℤ) + outer < a + offspringIncrementSum (w.take m)) ∧
      ∀ m ≤ r+j, (1 : ℤ) + outer ≤ a + offspringIncrementSum (w.take m) := by
  let earlier := first ++ middle
  have hPrefix : ReadsOffspringWord (q+k) earlier 0 :=
    ((show ReadsOffspringWord (q+k) first k from by simpa using hf.addPending k)).append hm
  have hEnd : (q : ℤ) + (k : ℤ) + offspringIncrementSum earlier = 0 := by
    have h := hPrefix.total
    omega
  have hEnter : (q : ℤ) + k + 1 + outer +
      offspringIncrementSum ((earlier ++ last).take earlier.length) = 1 + outer := by
    rw [List.take_append_of_le_length le_rfl,List.take_length]
    omega
  have hEarly (m : ℕ) (h : m < earlier.length) :
      (1 : ℤ) + outer < (q : ℤ)+k+1+outer+offspringIncrementSum ((earlier++last).take m) := by
    have hp := hPrefix.properPrefix h
    rw [List.take_append_of_le_length h.le]
    omega
  refine ⟨hEnter,hEarly,fun m hM => ?_⟩
  change (1 : ℤ) + outer ≤ (q : ℤ)+k+1+outer+offspringIncrementSum ((earlier++last).take m)
  change m ≤ earlier.length + j at hM
  rcases lt_trichotomy m earlier.length with h | h | h
  · have hp := hEarly m h
    omega
  · rw [h,hEnter] <;> omega
  · have hmLen : m-earlier.length < last.length := by omega
    have hp := hl.properPrefix hmLen
    rw [List.take_append,List.take_of_length_le h.le,offspringIncrementSum_concat]
    omega

end WP.V5.Brownian.BC.OrdinaryOffspring
