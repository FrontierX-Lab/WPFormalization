import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Infix

/-! A degree word consumes an ordered forest by reading one pending vertex
per letter, adding that vertex's offspring to the pending vertices. -/

set_option autoImplicit false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- Starting with `a` pending vertices, the word consumes one vertex at
each step and puts its actual children on the stack. -/
inductive ReadsOffspringWord : ℕ → List ℕ → ℕ → Prop
  | empty (a : ℕ) : ReadsOffspringWord a [] a
  | step {a k b : ℕ} {tail : List ℕ} :
      ReadsOffspringWord (a + k) tail b → ReadsOffspringWord (a + 1) (k :: tail) b

theorem ReadsOffspringWord.append {a b c : ℕ} {x y : List ℕ}
    (hx : ReadsOffspringWord a x b) (hy : ReadsOffspringWord b y c) :
    ReadsOffspringWord a (x ++ y) c := by
  induction hx with
  | empty => exact hy
  | step _ ih => exact .step (ih hy)

theorem ReadsOffspringWord.addPending {a b : ℕ} {x : List ℕ}
    (hx : ReadsOffspringWord a x b) (d : ℕ) : ReadsOffspringWord (a + d) x (b + d) := by
  induction hx with
  | empty => exact .empty _
  | @step a k b tail _ ih =>
    have hStep : ReadsOffspringWord (a + d + k) tail (b + d) := by
      simpa only [Nat.add_right_comm] using ih
    simpa only [Nat.add_right_comm] using ReadsOffspringWord.step hStep

def offspringIncrementSum (x : List ℕ) : ℤ :=
  (x.map fun k : ℕ => (k : ℤ) - 1).sum

theorem ReadsOffspringWord.total {a b : ℕ} {x : List ℕ}
    (hx : ReadsOffspringWord a x b) : (a : ℤ) + offspringIncrementSum x = (b : ℤ) := by
  induction hx with
  | empty => simp [offspringIncrementSum]
  | step _ ih =>
    simp only [offspringIncrementSum, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem ReadsOffspringWord.properPrefix {a b : ℕ} {x : List ℕ}
    (hx : ReadsOffspringWord a x b) {m : ℕ} (hm : m < x.length) :
    0 < (a : ℤ) + offspringIncrementSum (x.take m) := by
  induction hx generalizing m with
  | empty => simp at hm
  | @step a k b tail _ ih =>
    cases m with
    | zero => simp [offspringIncrementSum]
    | succ m =>
      have hSub := ih (Nat.lt_of_succ_lt_succ hm)
      simp only [offspringIncrementSum, List.take_succ_cons, List.map_cons, List.sum_cons] at hSub ⊢
      omega

theorem ReadsOffspringWord.nil_iff {a b : ℕ} : ReadsOffspringWord a [] b ↔ a = b := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .empty _

theorem ReadsOffspringWord.cons_iff {a k b : ℕ} {w : List ℕ} :
    ReadsOffspringWord a (k :: w) b ↔ ∃ d : ℕ, a = d + 1 ∧ ReadsOffspringWord (d + k) w b := by
  constructor
  · intro h
    cases h with
    | step h => exact ⟨_, rfl, h⟩
  · rintro ⟨d, rfl, h⟩
    exact .step h

/-- The terminal balance and all proper prefix balances characterize the
finite ordered exploration starting from the given pending count. -/
theorem readsOffspringWord_iff_balance (a b : ℕ) (w : List ℕ) :
    ReadsOffspringWord a w b ↔
      (a : ℤ) + offspringIncrementSum w = (b : ℤ) ∧
        ∀ m < w.length, 0 < (a : ℤ) + offspringIncrementSum (w.take m) := by
  refine ⟨fun h => ⟨h.total, fun _ hm => h.properPrefix hm⟩, ?_⟩
  induction w generalizing a with
  | nil =>
    intro h
    apply ReadsOffspringWord.nil_iff.mpr
    simp only [offspringIncrementSum, List.map_nil, List.sum_nil, add_zero] at h
    omega
  | cons k w ih =>
    rintro ⟨hSum, hPrefix⟩
    have hPos : 0 < (a : ℤ) := by simpa [offspringIncrementSum] using hPrefix 0 (by simp)
    apply ReadsOffspringWord.cons_iff.mpr
    refine ⟨a - 1, by omega, ih _ ⟨?_, ?_⟩⟩
    · simp only [offspringIncrementSum, List.map_cons, List.sum_cons] at hSum ⊢
      omega
    · intro m hm
      have h := hPrefix (m + 1) (by simpa using hm)
      simp only [offspringIncrementSum, List.take_succ_cons, List.map_cons, List.sum_cons] at h ⊢
      omega

/-- An ordered exploration with `a + b` pending vertices splits where the
first `a` full descendant trees are exhausted. -/
theorem ReadsOffspringWord.split {a b : ℕ} {w : List ℕ}
    (h : ReadsOffspringWord (a + b) w 0) :
    ∃ u v, w = u ++ v ∧ ReadsOffspringWord a u 0 ∧ ReadsOffspringWord b v 0 := by
  induction w generalizing a b with
  | nil =>
    have hsum := ReadsOffspringWord.nil_iff.mp h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a b
    exact ⟨[], [], rfl, .empty 0, .empty 0⟩
  | cons k w ih =>
    cases a with
    | zero => exact ⟨[], k :: w, rfl, .empty 0, by simpa using h⟩
    | succ a =>
      obtain ⟨c, hc, ht⟩ := ReadsOffspringWord.cons_iff.mp h
      have hh : ReadsOffspringWord (a + k + b) w 0 := by
        have hc' : c + k = a + k + b := by omega
        simpa only [hc'] using ht
      obtain ⟨u, v, hu, hReadU, hReadV⟩ := ih hh
      exact ⟨k :: u, v, congrArg (List.cons k) hu, .step hReadU, hReadV⟩

/-- An exploration never consumes any vertices while starting from zero. -/
theorem ReadsOffspringWord.eq_nil_of_zero {w : List ℕ} (h : ReadsOffspringWord 0 w 0) :
    w = [] := by
  cases w with
  | nil => rfl
  | cons k w =>
    obtain ⟨a, ha, _⟩ := ReadsOffspringWord.cons_iff.mp h
    omega

/-- Every completed ordered forest has a decomposition into complete tree
words, in the original reading order and with the exact initial arity. -/
theorem ReadsOffspringWord.exists_forest {a : ℕ} {w : List ℕ}
    (h : ReadsOffspringWord a w 0) :
    ∃ forest : List (List ℕ), forest.length = a ∧ forest.flatten = w ∧
      ∀ u ∈ forest, ReadsOffspringWord 1 u 0 := by
  induction a generalizing w with
  | zero => exact ⟨[], rfl, h.eq_nil_of_zero.symm, by simp⟩
  | succ a ih =>
    have h' : ReadsOffspringWord (1 + a) w 0 := by simpa [Nat.add_comm] using h
    obtain ⟨u, v, hEq, hU, hV⟩ := h'.split
    obtain ⟨forest, hLen, hFlat, hFor⟩ := ih hV
    refine ⟨u :: forest, by simp [hLen], by simp [hFlat, hEq], ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hU
    · exact hFor _ ht

private theorem ReadsOffspringWord.not_lt_length_of_append_eq {a : ℕ} {x y u v : List ℕ}
    (hx : ReadsOffspringWord a x 0) (hy : ReadsOffspringWord a y 0)
    (hEq : x ++ u = y ++ v) : ¬ x.length < y.length := by
  intro hLt
  have hTake : y.take x.length = x := by
    rw [← List.take_append_of_le_length (l₂ := v) hLt.le, ← hEq, List.take_left]
  have hPos := hy.properPrefix hLt
  rw [hTake] at hPos
  have hTotal := hx.total
  omega

/-- Two completed words at the head of the same stream have the same
termination point and therefore coincide. -/
theorem ReadsOffspringWord.eq_of_append_eq {a : ℕ} {x y u v : List ℕ}
    (hx : ReadsOffspringWord a x 0) (hy : ReadsOffspringWord a y 0)
    (hEq : x ++ u = y ++ v) : x = y := by
  have h₁ := hx.not_lt_length_of_append_eq hy hEq
  have h₂ := hy.not_lt_length_of_append_eq hx hEq.symm
  have hLen : y.length = x.length := by omega
  have hTake := congrArg (List.take x.length) hEq
  simpa only [List.take_left, List.take_left' hLen] using hTake

/-- Flattening an ordered forest of completed tree words is injective
when the number of trees is fixed. -/
theorem ordinaryCompletedForest_eq_of_flatten_eq {f g : List (List ℕ)}
    (hLen : f.length = g.length) (hFlat : f.flatten = g.flatten)
    (hF : ∀ w ∈ f, ReadsOffspringWord 1 w 0)
    (hG : ∀ w ∈ g, ReadsOffspringWord 1 w 0) : f = g := by
  induction f generalizing g with
  | nil =>
    cases g <;> simp_all
  | cons x f ih =>
    cases g with
    | nil => simp at hLen
    | cons y g =>
      have hx := hF x (List.mem_cons_self)
      have hy := hG y (List.mem_cons_self)
      have hHead : x = y := hx.eq_of_append_eq hy hFlat
      subst y
      have hTail : f.flatten = g.flatten := List.append_cancel_left hFlat
      exact congrArg (List.cons x) (ih (by simpa using hLen) hTail
        (fun w hw => hF w (List.mem_cons_of_mem _ hw))
        (fun w hw => hG w (List.mem_cons_of_mem _ hw)))

end WP.V5.Brownian.BC.OrdinaryOffspring
