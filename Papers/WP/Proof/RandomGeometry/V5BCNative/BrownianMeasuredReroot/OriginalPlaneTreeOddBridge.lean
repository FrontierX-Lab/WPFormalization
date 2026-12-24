import Papers.WP.Proof.RandomGeometry.V5BCNative.BCFiniteBridgeCycleLemma
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformPlaneLabelledTrees
import Mathlib.Data.List.Rotate

/-! The unconditioned choice of increments with total sum minus one
has exactly one cyclic shift whose proper prefixes are nonnegative. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open DyckStep WP.V5.Brownian.BC

/-- A simple walk with exactly one more downward than upward step. -/
abbrev OddBridge (m : ℕ) :=
  {l : List DyckStep // l.length = 2 * m + 1 ∧ l.count U = m ∧ l.count D = m + 1}

namespace OddBridge

variable {m : ℕ}

def rotate (w : OddBridge m) (k : ℕ) : OddBridge m :=
  ⟨w.val.rotate k, (List.length_rotate _ _).trans w.property.1,
    ((List.rotate_perm _ _).count_eq U).trans w.property.2.1,
    ((List.rotate_perm _ _).count_eq D).trans w.property.2.2⟩

theorem rotate_rotate (w : OddBridge m) (i j : ℕ) :
    (w.rotate i).rotate j = w.rotate (i + j) :=
  Subtype.ext (List.rotate_rotate _ _ _)

theorem rotate_length (w : OddBridge m) : w.rotate (2 * m + 1) = w := by
  apply Subtype.ext
  change w.val.rotate (2 * m + 1) = w.val
  exact (congrArg (List.rotate w.val) w.property.1.symm).trans (List.rotate_length w.val)

theorem rotate_cancel (w : OddBridge m) (k : Fin (2 * m + 1)) :
    (w.rotate k.val).rotate (2 * m + 1 - k.val) = w := by
  rw [rotate_rotate, Nat.add_sub_of_le k.isLt.le, rotate_length]

theorem rotate_cancel' (w : OddBridge m) (k : Fin (2 * m + 1)) :
    (w.rotate (2 * m + 1 - k.val)).rotate k.val = w := by
  rw [rotate_rotate, Nat.sub_add_cancel k.isLt.le, rotate_length]

/-- A nonnegative proper prefix test with the same clock as the walk. -/
def Good (w : OddBridge m) : Prop :=
  ∀ i : Fin (2 * m + 1), (w.val.take i.val).count D ≤ (w.val.take i.val).count U

private def stepAt (l : List DyckStep) (k : ℕ) : ℤ :=
  if h : k < l.length then if l[k] = U then 1 else -1 else 0

private theorem prefix_eq (l : List DyckStep) (k : ℕ) (hk : k ≤ l.length) :
    ∑ j ∈ Finset.range k, stepAt l j =
      ((l.take k).count U : ℤ) - (l.take k).count D := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.lt_of_succ_le hk
    rw [Finset.sum_range_succ, ih h.le, List.take_succ_eq_append_getElem h,
      List.count_append, List.count_append, stepAt, dite_eq_left h]
    cases h' : l[k] <;> simp <;> omega

/-- The actual integer walk, indexed before a chosen step. -/
def height (w : OddBridge m) (k : ℕ) : ℤ :=
  ((w.val.take k).count U : ℤ) - (w.val.take k).count D

theorem prefix_terminal (w : OddBridge m) : w.height (2 * m + 1) = -1 := by
  rw [height, List.take_of_length_le w.property.1.le, w.property.2.1, w.property.2.2]
  omega

private theorem step_terminal (w : OddBridge m) :
    ∑ j ∈ Finset.range (2 * m + 1), stepAt w.val j = -1 :=
  (prefix_eq _ _ w.property.1.ge).trans w.prefix_terminal

private theorem rotated_sum (w : OddBridge m) (k i : Fin (2 * m + 1)) :
    ∑ j ∈ Finset.range i.val, stepAt w.val ((k.val + j) % (2 * m + 1)) =
      (w.rotate k.val).height i.val := by
  have hi : i.val ≤ (w.val.rotate k.val).length := by
    rw [List.length_rotate, w.property.1]
    exact i.isLt.le
  refine Eq.trans ?_ (prefix_eq (w.val.rotate k.val) i.val hi)
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < (w.val.rotate k.val).length := (Finset.mem_range.mp hj).trans_le hi
  have hm : (k.val + j) % (2 * m + 1) < w.val.length := by
    rw [w.property.1]
    exact Nat.mod_lt _ (Nat.succ_pos _)
  rw [stepAt, dite_eq_left hm, stepAt, dite_eq_left hj', List.getElem_rotate]
  have h : (k.val + j) % (2 * m + 1) = (j + k.val) % w.val.length := by
    rw [w.property.1, add_comm k.val]
  simp only [h]

theorem good_iff_prefix (w : OddBridge m) :
    w.Good ↔ ∀ i : Fin (2 * m + 1), 0 ≤ w.height i.val := by
  unfold Good height
  simp only [sub_nonneg, Int.ofNat_le]

/-- Uniqueness counts the rotation index, even before taking a quotient
by cyclic shifts or assigning a law. -/
theorem unique_good_rotation (w : OddBridge m) :
    ∃! k : Fin (2 * m + 1), (w.rotate k.val).Good := by
  have h := bridge_existsUnique_nonnegative_rotated_sums (Nat.succ_pos _) _ w.step_terminal
  simpa only [good_iff_prefix, rotated_sum] using h

/-- The cyclic shift formula, measured at the physical bridge slots. -/
theorem height_rotate (w : OddBridge m) (k i : Fin (2 * m + 1)) :
    (w.rotate k.val).height i.val =
      bridgeCyclicPrefix (fun j : Fin (2 * m + 1) => w.height j.val) k (k + i) := by
  have he := bridgeCyclicPrefix_eq_rotated_sum _ w.step_terminal k i
  have hS : (fun t : Fin (2 * m + 1) => ∑ b ∈ Finset.range t.val, stepAt w.val b) =
      (fun j : Fin (2 * m + 1) => w.height j.val) := by
    funext t
    exact prefix_eq _ _ (t.isLt.le.trans w.property.1.ge)
  change bridgeCyclicPrefix _ k (k + i) = _ at he
  rw [hS, rotated_sum] at he
  exact he.symm

/-- This reading is the Vervaat shift at the first proper-prefix minimum. -/
theorem good_rotation_minimum (w : OddBridge m) (k : Fin (2 * m + 1))
    (h : (w.rotate k.val).Good) :
    (∀ j : Fin (2 * m + 1), w.height k.val ≤ w.height j.val) ∧
      ∀ j : Fin (2 * m + 1), j < k → w.height k.val < w.height j.val := by
  let s := fun j : Fin (2 * m + 1) => w.height j.val
  apply (bridgeCyclicPrefix_nonneg_iff_firstMinimum s k).mp
  intro j
  let i := j - k
  have hi : k + i = j := add_sub_cancel _ _
  rw [← hi]
  exact le_trans ((good_iff_prefix _).mp h i) (height_rotate w k i).le

end OddBridge
end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
