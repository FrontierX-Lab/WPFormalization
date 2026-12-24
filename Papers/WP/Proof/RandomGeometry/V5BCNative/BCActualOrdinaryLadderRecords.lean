import Papers.WP.Proof.RandomGeometry.V5BCNative.BCOrdinaryFiniteWordParsing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Reversed weak ladder records on the exact ordered arity word. A complete
previous black subtree contributes no ancestor, and the actual root
contributes one ancestor to every nonroot vertex. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open scoped BigOperators

/-- The original integer arity walk at the boundary before index `i`. -/
def ordinaryArityWalkAt (x : List ℕ) (i : ℕ) : ℤ := offspringIncrementSum (x.take i)

/-- Index `j` is a weak lower record when the original path is read
backward from the boundary before the actual vertex `i`. -/
def ordinaryArityWeakLadderRecord (x : List ℕ) (i j : ℕ) : Prop :=
  ∀ r : ℕ, j < r → r ≤ i → ordinaryArityWalkAt x j ≤ ordinaryArityWalkAt x r

open Classical in
/-- The genuine weak ladder-record count at the original vertex boundary. -/
def ordinaryArityLadderCount (x : List ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if ordinaryArityWeakLadderRecord x i j then 1 else 0

@[simp] theorem ordinaryArityLadderCount_zero (x : List ℕ) : ordinaryArityLadderCount x 0 = 0 := by
  simp [ordinaryArityLadderCount]

private theorem ordinaryArityWalkAt_append_first (p q : List ℕ) (i : ℕ) (hi : i ≤ p.length) :
    ordinaryArityWalkAt (p ++ q) i = ordinaryArityWalkAt p i := by
  rw [ordinaryArityWalkAt,ordinaryArityWalkAt,List.take_append_of_le_length hi]

private theorem ordinaryArityWalkAt_append_second (p q : List ℕ) (i : ℕ) :
    ordinaryArityWalkAt (p ++ q) (p.length + i) =
      offspringIncrementSum p + ordinaryArityWalkAt q i := by
  rw [ordinaryArityWalkAt,ordinaryArityWalkAt,List.take_append]
  simp [offspringIncrementSum,List.take_of_length_le (by omega : p.length ≤ p.length + i)]

private theorem ordinaryArityWalkAt_cons_succ (k : ℕ) (x : List ℕ) (i : ℕ) :
    ordinaryArityWalkAt (k :: x) (i + 1) = ((k : ℤ) - 1) + ordinaryArityWalkAt x i := by
  simp [ordinaryArityWalkAt,offspringIncrementSum]

private theorem ordinaryArityWeakLadderRecord_append_second (p q : List ℕ) (i j : ℕ) :
    ordinaryArityWeakLadderRecord (p ++ q) (p.length + i) (p.length + j) ↔
      ordinaryArityWeakLadderRecord q i j := by
  constructor
  · intro h r hr hi
    have he := h (p.length + r) (by omega) (by omega)
    rw [ordinaryArityWalkAt_append_second,ordinaryArityWalkAt_append_second] at he
    omega
  · intro h r hr hi
    let s := r - p.length
    have hs : r = p.length + s := by dsimp [s]; omega
    rw [hs,ordinaryArityWalkAt_append_second,ordinaryArityWalkAt_append_second]
    have he := h s (by omega) (by omega)
    omega

/-- Concatenating unopened later child words does not alter any weak
ladder record of a vertex in the current true child. -/
theorem ordinaryArityLadderCount_append_first (p q : List ℕ) (i : ℕ) (hi : i ≤ p.length) :
    ordinaryArityLadderCount (p ++ q) i = ordinaryArityLadderCount p i := by
  classical
  unfold ordinaryArityLadderCount
  apply Finset.sum_congr rfl
  intro j hj
  have hJ : j ≤ p.length := by have := Finset.mem_range.mp hj; omega
  have hRecord : ordinaryArityWeakLadderRecord (p ++ q) i j ↔
      ordinaryArityWeakLadderRecord p i j := by
    unfold ordinaryArityWeakLadderRecord
    constructor <;> intro H r hr hri <;>
      simpa only [ordinaryArityWalkAt_append_first p q j hJ,
        ordinaryArityWalkAt_append_first p q r (hri.trans hi)] using H r hr hri
  by_cases h : ordinaryArityWeakLadderRecord p i j
  · rw [ite_eq_left (hRecord.mpr h),ite_eq_left h]
  · rw [ite_eq_right (fun hn => h (hRecord.mp hn)),ite_eq_right h]

/-- A whole completed earlier child has no ancestor of any later vertex
and therefore contributes zero to the weak ladder-record count. -/
theorem ordinaryArityLadderCount_skip_completed (p q : List ℕ)
    (hp : ReadsOffspringWord 1 p 0) (i : ℕ) :
    ordinaryArityLadderCount (p ++ q) (p.length + i) = ordinaryArityLadderCount q i := by
  classical
  unfold ordinaryArityLadderCount
  rw [Finset.sum_range_add]
  have hZero : (∑ j ∈ Finset.range p.length,
      if ordinaryArityWeakLadderRecord (p ++ q) (p.length + i) j then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hJ := Finset.mem_range.mp hj
    have hFalse : ¬ ordinaryArityWeakLadderRecord (p ++ q) (p.length + i) j := by
      intro hj'
      have hStep := hj' p.length hJ (Nat.le_add_right ..)
      have hPrefix := hp.properPrefix hJ
      have hTotal := hp.total
      rw [ordinaryArityWalkAt_append_first p q j hJ.le,
        ordinaryArityWalkAt_append_first p q p.length le_rfl] at hStep
      simp only [ordinaryArityWalkAt,List.take_length] at hStep
      omega
    rw [ite_eq_right hFalse]
  rw [hZero,zero_add]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ordinaryArityWeakLadderRecord_append_second]

private theorem ordinaryArityWeakLadderRecord_cons_succ (k : ℕ) (p : List ℕ) (i j : ℕ) :
    ordinaryArityWeakLadderRecord (k :: p) (i + 1) (j + 1) ↔
      ordinaryArityWeakLadderRecord p i j := by
  constructor
  · intro h r hr hi
    have h' := h (r + 1) (by omega) (by omega)
    rw [ordinaryArityWalkAt_cons_succ,ordinaryArityWalkAt_cons_succ] at h'
    omega
  · intro h r hr hi
    cases r with
    | zero => omega
    | succ r =>
      rw [ordinaryArityWalkAt_cons_succ,ordinaryArityWalkAt_cons_succ]
      have h' := h r (by omega) (by omega)
      omega

/-- The true root adds its weak ladder record to each nonroot vertex. -/
theorem ordinaryArityLadderCount_cons_root (k : ℕ) (p : List ℕ)
    (hTree : ReadsOffspringWord 1 (k :: p) 0) (i : ℕ) (hi : i < p.length) :
    ordinaryArityLadderCount (k :: p) (i + 1) = ordinaryArityLadderCount p i + 1 := by
  classical
  unfold ordinaryArityLadderCount
  rw [Finset.sum_range_succ']
  have hRoot : ordinaryArityWeakLadderRecord (k :: p) (i + 1) 0 := by
    intro r _ hr
    have h := hTree.properPrefix (m := r) (by simp; omega)
    change 0 < (1 : ℤ) + ordinaryArityWalkAt (k :: p) r at h
    change 0 ≤ ordinaryArityWalkAt (k :: p) r
    omega
  simp only [ite_eq_left hRoot,ordinaryArityWeakLadderRecord_cons_succ]

end WP.V5.Brownian.BC.OrdinaryOffspring
