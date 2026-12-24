import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeJet

/-! The trace of the exterior cup product and the alternating boundary of a frame chain. -/

noncomputable section
set_option autoImplicit false

open Matrix Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {z : V}

open Gauge

/-- Ordered exterior product of the entrywise differentials. -/
def wedge : List (Gauge z) → Mat V
  | [] => 1
  | g :: l => g.diff * wedge l

/-- Inverse of the total frame change, in degree zero. -/
def undo : List (Gauge z) → Mat V
  | [] => 1
  | g :: l => undo l * g.back

theorem wedge_snoc (l : List (Gauge z)) (h : Gauge z) :
    wedge (l ++ [h]) = wedge l * h.diff := by
  induction l with
  | nil => simp [wedge]
  | cons g l ih => simp only [List.cons_append, wedge, ih, mul_assoc]

theorem undo_snoc (l : List (Gauge z)) (h : Gauge z) :
    undo (l ++ [h]) = h.back * undo l := by
  induction l with
  | nil => simp [undo]
  | cons g l ih => simp only [List.cons_append, undo, ih, mul_assoc]

/-- The trace of the cup product in coordinates on a chain of overlaps. -/
def cup (l : List (Gauge z)) : Forms V := (wedge l * undo l).trace

/-- Merge adjacent changes, starting at the first interior face. -/
def merge : List (Gauge z) → Mat V
  | [] => 0
  | [_] => 0
  | g :: h :: l => (g * h).diff * wedge l - g.diff * merge (h :: l)

theorem telescope (g : Gauge z) (l : List (Gauge z)) (h : Gauge z) :
    merge (g :: (l ++ [h])) = g.coeff * wedge (l ++ [h]) +
      (-1 : Mat V) ^ l.length * wedge (g :: l) * h.coeff := by
  induction l generalizing g with
  | nil => simp [merge, wedge, diff_mul, add_comm]
  | cons k l ih =>
    rw [List.cons_append, merge, ih, diff_mul, List.length_cons, pow_succ]
    simp only [wedge]
    simp only [add_mul, mul_add, mul_neg, mul_one, neg_mul, mul_assoc]
    rw [← mul_assoc _ ((-1 : Mat V) ^ l.length),
      (Commute.neg_one_left g.diff).pow_left l.length |>.eq.symm]
    rw [mul_assoc]
    abel

theorem trace_start (g : Gauge z) (l : List (Gauge z)) :
    (g.coeff * wedge l * undo (g :: l)).trace = cup l := by
  rw [undo, ← mul_assoc, ← g.cycle, ← mul_assoc, ← mul_assoc, cancel', one_mul, cup]

theorem trace_end (l : List (Gauge z)) (h : Gauge z) :
    (wedge l * h.coeff * undo (l ++ [h])).trace = cup l := by
  rw [undo_snoc, ← mul_assoc, mul_assoc _ h.coeff, cancel, mul_one, cup]

/-- Alternating sum over interior faces, with the first interior term positive. -/
def middle (l : List (Gauge z)) : Forms V := (merge l * undo l).trace

theorem cocycle (g : Gauge z) (l : List (Gauge z)) (h : Gauge z) :
    cup (l ++ [h]) - middle (g :: (l ++ [h])) +
      (-1 : Forms V) ^ l.length * cup (g :: l) = 0 := by
  rw [middle, telescope, add_mul, Matrix.trace_add, trace_start,
    ← List.cons_append, mul_assoc ((-1 : Mat V) ^ _), mul_assoc ((-1 : Mat V) ^ _)]
  have sign (n : ℕ) (A : Mat V) :
      (((-1 : Mat V) ^ n) * A).trace = (-1 : Forms V) ^ n * A.trace := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, neg_one_mul, trace_neg, ih,
        pow_succ' (-1 : Forms V), mul_assoc, neg_one_mul]
  rw [sign, trace_end]
  abel

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
