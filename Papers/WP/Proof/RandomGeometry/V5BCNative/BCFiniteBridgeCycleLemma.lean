import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

/-! The integer cycle lemma used for the conditioned Galton–Watson
Łukasiewicz walk. Prefix values are indexed by the vertices of the cycle;
its terminal value is minus one. -/

set_option autoImplicit false

namespace WP.V5.Brownian.BC

/-- The walk started at cycle index `k`, read at the original index `j`.
Crossing the original seam adds the terminal value `-1`. -/
def bridgeCyclicPrefix {n : ℕ} (s : Fin n → ℤ) (k j : Fin n) : ℤ :=
  if k ≤ j then s j - s k else s j - s k - 1

/-- Proper integer prefixes of the rotated bridge are nonnegative
exactly at the first minimum of the original proper prefixes. -/
theorem bridgeCyclicPrefix_nonneg_iff_firstMinimum {n : ℕ} (s : Fin n → ℤ) (k : Fin n) :
    (∀ j, 0 ≤ bridgeCyclicPrefix s k j) ↔
      (∀ j, s k ≤ s j) ∧ (∀ j < k, s k < s j) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · have h₁ := h j
      unfold bridgeCyclicPrefix at h₁
      split at h₁ <;> omega
    · have h₁ := h j
      rw [bridgeCyclicPrefix, ite_eq_right (not_le.mpr hj)] at h₁
      omega
  · rintro ⟨hMin, hFirst⟩ j
    by_cases h : k ≤ j
    · rw [bridgeCyclicPrefix, ite_eq_left h, sub_nonneg]
      exact hMin j
    · have hj := hFirst j (lt_of_not_ge h)
      rw [bridgeCyclicPrefix, ite_eq_right h]
      omega

/-- A nonempty integer bridge of terminal value `-1` has one good rotation.
The set of good rotations consists of its first proper-prefix minimizer. -/
theorem bridge_existsUnique_nonnegative_rotation {n : ℕ} (hn : 0 < n) (s : Fin n → ℤ) :
    ∃! k, ∀ j, 0 ≤ bridgeCyclicPrefix s k j := by
  classical
  have hUniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ s hUniv
  let minima := Finset.univ.filter (fun j => s j = s a)
  have hNonempty : minima.Nonempty := ⟨a, by simp [minima]⟩
  let k := minima.min' hNonempty
  have hk : s k = s a := (Finset.mem_filter.mp (Finset.min'_mem minima hNonempty)).2
  have hMin (j : Fin n) : s k ≤ s j := hk ▸ ha j (Finset.mem_univ j)
  have hFirst (j : Fin n) (hj : j < k) : s k < s j := by
    refine lt_of_le_of_ne (hMin j) ?_
    intro he
    have hjMem : j ∈ minima := Finset.mem_filter.mpr ⟨Finset.mem_univ j, he.symm.trans hk⟩
    exact (not_le_of_gt hj) (Finset.min'_le minima j hjMem)
  refine ⟨k, (bridgeCyclicPrefix_nonneg_iff_firstMinimum s k).mpr ⟨hMin, hFirst⟩, ?_⟩
  intro j hj
  obtain ⟨hjMin, hjFirst⟩ := (bridgeCyclicPrefix_nonneg_iff_firstMinimum s j).mp hj
  exact le_antisymm (le_of_not_gt fun h => (not_lt_of_ge (hMin j)) (hjFirst k h))
    (le_of_not_gt fun h => (not_lt_of_ge (hjMin k)) (hFirst j h))

/-- The count of nonnegative rotations is one, with each rotation counted
at its actual index, even before placing a probability law on the words. -/
theorem bridge_card_nonnegative_rotations {n : ℕ} (hn : 0 < n) (s : Fin n → ℤ) :
    ((Finset.univ : Finset (Fin n)).filter
      (fun k => ∀ j, 0 ≤ bridgeCyclicPrefix s k j)).card = 1 := by
  obtain ⟨k, hk, hUnique⟩ := bridge_existsUnique_nonnegative_rotation hn s
  apply Finset.card_eq_one.mpr
  refine ⟨k, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨hUnique j, fun h => h.symm ▸ hk⟩


open scoped BigOperators

/-- The cyclic prefix formula reads the actual sums of the rotated
increments, including the part of the interval after wrapping around. -/
theorem bridgeCyclicPrefix_eq_rotated_sum {n : ℕ} (x : ℕ → ℤ)
    (hEnd : ∑ k ∈ Finset.range n, x k = -1) (i m : Fin n) :
    let j : Fin n := ⟨(i.val + m.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    bridgeCyclicPrefix (fun j => ∑ k ∈ Finset.range j.val, x k) i j =
      ∑ k ∈ Finset.range m.val, x ((i.val + k) % n) := by
  intro j
  let S (a : ℕ) := ∑ k ∈ Finset.range a, x k
  change bridgeCyclicPrefix (fun j => S j.val) i j = _
  by_cases h : i.val + m.val < n
  · have hj : j.val = i.val + m.val := Nat.mod_eq_of_lt h
    have hij : i ≤ j := by change i.val ≤ j.val; omega
    have hSum : S (i.val + m.val) = S i.val + ∑ k ∈ Finset.range m.val, x (i.val + k) := by
      simpa only [S, Nat.add_comm] using (Finset.sum_range_add x i.val m.val)
    rw [bridgeCyclicPrefix, ite_eq_left hij, hj, hSum, add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.mod_eq_of_lt (by have := Finset.mem_range.mp hk; omega)]
  · have hj : j.val = i.val + m.val - n := by
      change (i.val + m.val) % n = _
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hji : ¬ i ≤ j := by change ¬ i.val ≤ j.val; omega
    have hParts : m.val = (n - i.val) + j.val := by omega
    have hSum : S n = S i.val + ∑ k ∈ Finset.range (n - i.val), x (i.val + k) := by
      have hAdd : i.val + (n - i.val) = n := Nat.add_sub_of_le i.isLt.le
      simpa only [S, hAdd] using (Finset.sum_range_add x i.val (n - i.val))
    have hFirst : ∑ k ∈ Finset.range (n - i.val), x ((i.val + k) % n) =
        ∑ k ∈ Finset.range (n - i.val), x (i.val + k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Nat.mod_eq_of_lt (by have := Finset.mem_range.mp hk; omega)]
    have hSecond : ∑ k ∈ Finset.range j.val, x ((i.val + (n - i.val + k)) % n) = S j.val := by
      apply Finset.sum_congr rfl
      intro k hk
      have hKn : k < n := (Finset.mem_range.mp hk).trans j.isLt
      have hEq : i.val + (n - i.val + k) = n + k := by omega
      rw [hEq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hKn, Nat.mod_eq_of_lt hKn]
    conv_rhs => rw [hParts, Finset.sum_range_add]
    rw [hFirst, hSecond, bridgeCyclicPrefix, ite_eq_right hji]
    change S n = -1 at hEnd
    omega

/-- The actual cyclic increment sequence of a bridge ending at `-1`
has exactly one start with nonnegative proper prefixes. -/
theorem bridge_existsUnique_nonnegative_rotated_sums {n : ℕ} (hn : 0 < n) (x : ℕ → ℤ)
    (hEnd : ∑ k ∈ Finset.range n, x k = -1) :
    ∃! i : Fin n, ∀ m : Fin n, 0 ≤ ∑ k ∈ Finset.range m.val, x ((i.val + k) % n) := by
  let s (j : Fin n) := ∑ k ∈ Finset.range j.val, x k
  have hRead (i : Fin n) : (∀ j, 0 ≤ bridgeCyclicPrefix s i j) ↔
      (∀ m : Fin n, 0 ≤ ∑ k ∈ Finset.range m.val, x ((i.val + k) % n)) := by
    constructor
    · intro h m
      rw [← bridgeCyclicPrefix_eq_rotated_sum x hEnd i m]
      exact h _
    · intro h j
      have hTime : ∃ m : Fin n, (i.val + m.val) % n = j.val := by
        by_cases hij : i.val ≤ j.val
        · let m : Fin n := ⟨j.val - i.val, by have := j.isLt; omega⟩
          refine ⟨m, ?_⟩
          have hEq : i.val + m.val = j.val := by dsimp [m]; omega
          rw [hEq, Nat.mod_eq_of_lt j.isLt]
        · let m : Fin n := ⟨n + j.val - i.val, by have := i.isLt; omega⟩
          refine ⟨m, ?_⟩
          have hEq : i.val + m.val = n + j.val := by dsimp [m]; have := i.isLt; omega
          rw [hEq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_eq_of_lt j.isLt,
            Nat.mod_eq_of_lt j.isLt]
      obtain ⟨m, hm⟩ := hTime
      have he : (⟨(i.val + m.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext hm
      rw [← he, bridgeCyclicPrefix_eq_rotated_sum x hEnd i m]
      exact h m
  obtain ⟨i, hi, hu⟩ := bridge_existsUnique_nonnegative_rotation hn s
  exact ⟨i, (hRead i).mp hi, fun j hj => hu j ((hRead j).mpr hj)⟩

end WP.V5.Brownian.BC
