import Mathlib.Data.Tree.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
The finite-dimensional cells of the actual BC continuous-angle binary trees.
The incoming root leaf is not counted in `numLeaves`; the stock `nil` is a single edge.
-/

noncomputable section

open MeasureTheory Set

namespace WP.V5.BC

abbrev Shape := BinaryTree Unit

/-- Two child types per branching vertex, in preorder. -/
abbrev Coordinates (s : Shape) := Fin s.numNodes → ℝ × ℝ

def leftCoordinates (l r : Shape) (x : Coordinates (.node () l r)) : Coordinates l :=
  fun i ↦ x ⟨i.val + 1, by have := i.isLt; simp only [BinaryTree.numNodes]; omega⟩

def rightCoordinates (l r : Shape) (x : Coordinates (.node () l r)) : Coordinates r :=
  fun i ↦ x ⟨l.numNodes + i.val + 1, by
    have := i.isLt
    simp only [BinaryTree.numNodes]
    omega⟩

def firstAngles (l r : Shape) (x : Coordinates (.node () l r)) : ℝ × ℝ :=
  x ⟨0, by simp only [BinaryTree.numNodes]; omega⟩

@[fun_prop]
theorem measurable_leftCoordinates (l r : Shape) : Measurable (leftCoordinates l r) := by
  exact measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

@[fun_prop]
theorem measurable_rightCoordinates (l r : Shape) : Measurable (rightCoordinates l r) := by
  exact measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

@[fun_prop]
theorem measurable_firstAngles (l r : Shape) : Measurable (firstAngles l r) :=
  measurable_pi_apply _

/-- Literal BC angle constraints, including the initial/terminal type domain. -/
def Admissible (θ : ℝ) : (s : Shape) → Coordinates s → Prop
  | .nil, _ => 0 ≤ θ ∧ θ < Real.pi
  | .node () l r, x =>
    0 ≤ θ ∧ θ < Real.pi ∧
      θ < (firstAngles l r x).1 + (firstAngles l r x).2 ∧
      (firstAngles l r x).1 + (firstAngles l r x).2 < Real.pi ∧
      Admissible (firstAngles l r x).1 l (leftCoordinates l r x) ∧
      Admissible (firstAngles l r x).2 r (rightCoordinates l r x)

theorem measurableSet_admissible_joint (s : Shape) :
    MeasurableSet {p : ℝ × Coordinates s | Admissible p.1 s p.2} := by
  induction s with
  | nil =>
    exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)
  | node v l r hl hr =>
    cases v
    have hleft : Measurable fun p : ℝ × Coordinates (.node () l r) ↦
        ((firstAngles l r p.2).1, leftCoordinates l r p.2) := by fun_prop
    have hright : Measurable fun p : ℝ × Coordinates (.node () l r) ↦
        ((firstAngles l r p.2).2, rightCoordinates l r p.2) := by fun_prop
    have hsum : Measurable fun p : ℝ × Coordinates (.node () l r) ↦
        (firstAngles l r p.2).1 + (firstAngles l r p.2).2 := by fun_prop
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_lt measurable_fst hsum).inter
      ((measurableSet_lt hsum measurable_const).inter
      ((hl.preimage hleft).inter (hr.preimage hright)))))

theorem measurableSet_admissible (θ : ℝ) (s : Shape) :
    MeasurableSet {x : Coordinates s | Admissible θ s x} :=
  (measurableSet_admissible_joint s).preimage (measurable_const.prodMk measurable_id)

/-- Product Lebesgue volume of all continuous angle assignments. -/
def angleVolume (s : Shape) : Measure (Coordinates s) :=
  Measure.pi fun _ : Fin s.numNodes ↦ (volume : Measure (ℝ × ℝ))

/-- The actual BC cell at incoming type θ; not a probability measure. -/
def cellMeasure (θ : ℝ) (s : Shape) : Measure (Coordinates s) :=
  (angleVolume s).restrict {x | Admissible θ s x}

theorem cellMeasure_apply (θ : ℝ) (s : Shape) (A : Set (Coordinates s))
    (hA : MeasurableSet A) :
    cellMeasure θ s A = angleVolume s (A ∩ {x | Admissible θ s x}) :=
  Measure.restrict_apply hA

/-- A complete finite tree, with its actual real child types at all vertices. -/
def decode : (s : Shape) → Coordinates s → BinaryTree (ℝ × ℝ)
  | .nil, _ => .nil
  | .node () l r, x => .node (firstAngles l r x)
    (decode l (leftCoordinates l r x)) (decode r (rightCoordinates l r x))

theorem decode_shape (s : Shape) (x : Coordinates s) :
    (decode s x).map (fun _ ↦ ()) = s := by
  induction s with
  | nil => rfl
  | node v l r hl hr =>
    cases v
    simp only [decode, BinaryTree.map, hl, hr]

theorem decode_numLeaves (s : Shape) (x : Coordinates s) :
    (decode s x).numLeaves = s.numLeaves := by
  induction s with
  | nil => rfl
  | node v l r hl hr =>
    cases v
    simp only [decode, BinaryTree.numLeaves, hl, hr]

end WP.V5.BC
