import Papers.WP.Proof.Local.CutTree.TreeActionHolonomy
import Mathlib.Data.List.Chain

/-! A tree with arbitrarily labelled unoriented edges. Cancellation of
adjacent equal labels gives a distance from a chosen vertex. At every
local maximum both descending edges necessarily carry the same label. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.GenuineChildCut.TightStack
open WP.V5.Local.CutTree SimpleGraph Function

variable {α V : Type}

def Stack (α : Type) := {l : List α // l.IsChain (· ≠ ·)}

def push (x : α) (l : List α) : List α := by
  classical
  exact if l.head? = some x then l.tail else x :: l

lemma reduced (x : α) (l : List α) (h : l.IsChain (· ≠ ·)) :
    (push x l).IsChain (· ≠ ·) := by
  unfold push
  split
  · exact h.tail
  next hn =>
    refine List.isChain_cons.mpr ⟨?_, h⟩
    rintro y hy rfl
    exact hn hy

lemma twice (x : α) (l : List α) (h : l.IsChain (· ≠ ·)) : push x (push x l) = l := by
  cases l with
  | nil => simp [push]
  | cons y l =>
    by_cases hy : x = y
    · subst y
      have hn : l.head? ≠ some x := fun he =>
        (List.isChain_cons.mp h).1 x he rfl
      simp [push, hn]
    simp [push, Ne.symm hy]

def step (x : α) : Equiv.Perm (Stack α) where
  toFun l := ⟨push x l.val, reduced x _ l.property⟩
  invFun l := ⟨push x l.val, reduced x _ l.property⟩
  left_inv l := Subtype.ext (twice x _ l.property)
  right_inv l := Subtype.ext (twice x _ l.property)

lemma decrease (x : α) (l : List α) (h : (push x l).length ≤ l.length) :
    l.head? = some x := by
  by_contra hn
  simp [push, hn] at h

lemma reindex (f : α → α) (hf : Injective f) (x : α) (l : List α) :
    push (f x) (l.map f) = (push x l).map f := by
  cases l with
  | nil => simp [push]
  | cons y l =>
    by_cases h : y = x
    · subst y
      simp only [push, List.map_cons, List.head?_cons, ite_true, List.tail_cons]
    simp only [push, List.map_cons, List.head?_cons, Option.some.injEq, hf.eq_iff, h, ite_false]

variable {T : SimpleGraph V} (ht : T.IsTree) (e : V → V → α) (hs : ∀ x y, e x y = e y x)

def label (x y : V) := step (e x y)

include hs in
lemma reverse (x y : V) (_ : T.Adj x y) : label e y x = (label e x y)⁻¹ := by
  unfold label
  rw [hs x y]
  rfl

def word (x y : V) : List α :=
  (treePathProduct ht (label e) x y (⟨[], List.IsChain.nil⟩ : Stack α)).val

include hs in
theorem along {x y : V} (a : T.Adj x y) (z : V) :
    word ht e x z = push (e x y) (word ht e y z) := by
  unfold word
  rw [treePathProduct_trans ht _ (reverse e hs) x y z, treePathProduct_adj ht _ (reverse e hs) a]
  rfl

include hs in
theorem peak {x y z : V} (a : T.Adj x y) (b : T.Adj z y) (v : V)
    (h : (word ht e x v).length ≤ (word ht e y v).length)
    (k : (word ht e z v).length ≤ (word ht e y v).length) : e x y = e z y := by
  rw [along ht e hs a] at h
  rw [along ht e hs b] at k
  exact Option.some.inj ((decrease _ _ h).symm.trans (decrease _ _ k))

include hs in
theorem mapped (F : T →g T) (f : α → α) (hf : Injective f)
    (he : ∀ x y, e (F x) (F y) = f (e x y)) (x y : V) :
    word ht e (F x) (F y) = (word ht e x y).map f := by
  obtain ⟨p, hp⟩ := (ht.existsUnique_path x y).exists
  clear hp
  induction p with
  | nil =>
    unfold word
    rw [treePathProduct_self ht _ (reverse e hs), treePathProduct_self ht _ (reverse e hs)]
    rfl
  | cons a p ih =>
    rw [along ht e hs (F.map_adj a), along ht e hs a, ih, he, reindex f hf]

end WP.V5.GenuineChildCut.TightStack
end
