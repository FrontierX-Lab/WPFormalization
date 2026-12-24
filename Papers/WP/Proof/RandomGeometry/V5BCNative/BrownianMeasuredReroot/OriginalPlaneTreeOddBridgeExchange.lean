import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVervaatPath
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVervaatLaw
import Mathlib.Data.List.FinRange

/-! Coordinate transpositions preserve the entire space of odd bridges. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge

open DyckStep WP.V5.Brownian.BC WP.V5.Brownian.BC.OrdinaryOffspring

variable {m : ℕ}

local notation "Slot" => Fin (2 * m + 1)

private def letter (w : OddBridge m) (i : Slot) : DyckStep :=
  w.val[i.val]'(i.isLt.trans_eq w.property.1.symm)

private theorem ofFn_letter (w : OddBridge m) : List.ofFn w.letter = w.val := by
  apply List.ext_getElem
  · simp [w.property.1]
  · intro i hi hi'
    rw [List.getElem_ofFn]
    rfl

private def reorder (s : Equiv.Perm Slot) (w : OddBridge m) : OddBridge m :=
  let h := (s.ofFn_comp_perm w.letter).trans (List.Perm.of_eq w.ofFn_letter)
  ⟨List.ofFn (w.letter ∘ s), h.length_eq.trans w.property.1,
    (h.count_eq _).trans w.property.2.1, (h.count_eq _).trans w.property.2.2⟩

private theorem letter_reorder (s : Equiv.Perm Slot) (w : OddBridge m) (k : Slot) :
    (reorder s w).letter k = w.letter (s k) := by
  simp only [letter, reorder, List.getElem_ofFn, Function.comp_apply]

private theorem reorder_swap (i j : Slot) :
    Function.Involutive (reorder (Equiv.swap i j)) := by
  intro w
  refine Subtype.ext ?_
  rw [← ofFn_letter, ← ofFn_letter w]
  congr 1
  funext k
  rw [letter_reorder, letter_reorder, Equiv.swap_apply_self]

/-- Exchange two steps without changing either multiplicity. -/
def transpose (i j : Slot) : OddBridge m ≃ OddBridge m :=
  (reorder_swap i j).toPerm

def sign (w : OddBridge m) (i : Slot) : ℤ :=
  (actualBCMarkedOffspringStep (w.arityWord i)).1

private theorem sign_eq (w : OddBridge m) (i : Slot) :
    w.sign i = if w.letter i = U then 1 else -1 := by
  unfold sign arityWord actualBCMarkedOffspringStep letter
  split <;> norm_num

theorem sign_transpose (i j : Slot) (w : OddBridge m) (k : Slot) :
    (transpose i j w).sign k = w.sign (Equiv.swap i j k) := by
  change (reorder (Equiv.swap i j) w).sign k = _
  rw [sign_eq, sign_eq, letter_reorder]

theorem sign_abs (w : OddBridge m) (i : Slot) : |w.sign i| = 1 := by
  rw [sign_eq]
  split <;> simp

theorem sign_height (w : OddBridge m) (k : ℕ) (hk : k ≤ 2 * m + 1) :
    (∑ i : Slot, if i.val < k then w.sign i else 0) = w.height k :=
  w.arityWord_partial _ hk

theorem sign_sum (w : OddBridge m) : ∑ i, w.sign i = -1 := by
  simpa only [Fin.isLt, ite_true] using (w.sign_height _ le_rfl).trans w.prefix_terminal

theorem sum_transpose {G : Type*} [AddCommMonoid G] (i j : Slot) (f : OddBridge m → G) :
    (∑ w : OddBridge m, f (transpose i j w)) = ∑ w : OddBridge m, f w :=
  Equiv.sum_comp (transpose i j) f

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
