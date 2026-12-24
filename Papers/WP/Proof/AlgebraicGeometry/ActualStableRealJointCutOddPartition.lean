import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOddSum
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingProduct

/-! Inserting a spectator and interleaving two sets of spectator variables. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting

variable {g n : ℕ} {f k : List ℝ → ℝ}

theorem odd_erase {j : ℕ} (hj : j < n) (a : ℕ) {d : List ℕ} (hd : d.length = n - 1) :
    OddPolynomial n (fun L => D a L[j]! * block d (L.eraseIdx j)) := by
  induction n generalizing j d with
  | zero => omega
  | succ n ih =>
    change d.length = n at hd
    cases j with
    | zero =>
      refine ((odd_block hd).cons a).congr ?_
      rintro (_ | ⟨x,L⟩) hl
      · simp at hl
      rfl
    | succ j =>
      cases d with
      | nil => simp at hd; omega
      | cons k d =>
        have he := (ih (Nat.lt_of_succ_lt_succ hj) (d := d)
          (by simp only [List.length_cons] at hd; omega)).cons k
        refine he.congr ?_
        rintro (_ | ⟨x,L⟩) hl
        · simp at hl
        simp only [List.head!_cons, List.tail_cons, List.getElem!_cons_succ,
          List.eraseIdx_cons_succ, block_cons]
        rw [mul_left_comm]

def selectedCount (p : ℕ → Bool) (n : ℕ) := ((List.range n).filter p).length

theorem choose_count (p : ℕ → Bool) (L : List ℝ) :
    (choose p L).length = selectedCount p L.length := by simp [choose, selectedCount]

theorem count_succ (p : ℕ → Bool) (n : ℕ) :
    selectedCount p (n+1) = selectedCount (p ∘ Nat.succ) n + if p 0 then 1 else 0 := by
  cases e : p 0 <;>
    simp [selectedCount, List.range_succ_eq_map, List.filter_map, e, Function.comp_def]

theorem odd_partition (p : ℕ → Bool) {d e : List ℕ}
    (hd : d.length = selectedCount p n)
    (he : e.length = selectedCount (fun i => !p i) n) :
    OddPolynomial n (fun L => block d (choose p L) * block e (choose (fun i => !p i) L)) := by
  induction n generalizing p d e with
  | zero =>
    have h₀ : d = [] := List.length_eq_zero_iff.mp hd
    have h₁ : e = [] := List.length_eq_zero_iff.mp he
    subst d e
    refine (odd_block (e := []) rfl).congr ?_
    intro L _
    simp [block]
  | succ n ih =>
    rw [count_succ] at hd he
    cases h : p 0
    · simp only [h, Bool.not_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hd he
      cases e with
      | nil => simp at he
      | cons a e =>
        have h₁ := (ih (p ∘ Nat.succ) hd (e := e) (Nat.succ.inj he)).cons a
        refine h₁.congr ?_
        rintro (_ | ⟨x,L⟩) hl
        · simp at hl
        simp only [List.head!_cons, List.tail_cons, choose_cons, h, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, block_cons]
        rw [mul_left_comm]
        rfl
    · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero] at hd he
      cases d with
      | nil => simp at hd
      | cons a d =>
        have h₁ := (ih (p ∘ Nat.succ) (d := d) (Nat.succ.inj hd) he).cons a
        refine h₁.congr ?_
        rintro (_ | ⟨x,L⟩) hl
        · simp at hl
        simp only [List.head!_cons, List.tail_cons, choose_cons, h, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, block_cons]
        rw [mul_assoc]
        rfl

end Cutting
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
