import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisitTransfer

/-! A barrier adjacent to the first or last descent into a prescribed band. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {V : Type}

/-- A vertex from which simple descent reaches the marked ray before the tested interval. -/
def Exterior (C : CyclicLabelledContour V) (E : ℕ) (u : ℤ) (v : V) : Prop :=
  ∃ i ≤ E, C.corner i = v ∧
    ((∀ j ≤ i, u ≤ C.label (C.corner j)) ∨
     (∀ j, i ≤ j → j ≤ E → u ≤ C.label (C.corner j)))

/-- The case `right = false` starts on the prefix. The other case starts on the suffix.
The height unit is `r = K * R`, so the total barrier height is `16 * r`. -/
def Gate (C : CyclicLabelledContour V) (E : ℕ) (right : Bool) (z : ℤ)
    (stride r B : ℕ) (top : ℤ) : Prop :=
  ∃ (a b A : ℕ) (v : Forest) (x : ℤ),
    let T := A + 2 * v.numNodes
    let D := x - z + 4 * r
    let m := floorLabel v x
    2000 * (16 * r) ≤ D ∧ D ≤ 5000 * (16 * r) ∧
    b ≤ E ∧ a < A ∧ T < b ∧
    C.label (C.corner a) ≤ z + r ∧ C.label (C.corner b) ≤ z + r ∧
    (∀ i j, a ≤ i → i ≤ b → j ≤ E → C.corner i = C.corner j → (j < a ∨ b < j) →
      C.label (C.corner i) ≤ z + r ∧ Exterior C E (z + stride) (C.corner i)) ∧
    (if right then ∀ i, b ≤ i → i ≤ E → z + stride ≤ C.label (C.corner i)
     else ∀ i ≤ a, z + stride ≤ C.label (C.corner i)) ∧
    (∀ i, a ≤ i → i ≤ b → z - 8 * r ≤ C.label (C.corner i) ∧
      C.label (C.corner i) ≤ top) ∧
    (∀ i, a ≤ i → i ≤ b → (if right then T ≤ i else i ≤ A) →
      z - 2 * r ≤ C.label (C.corner i)) ∧
    (∃ i, a ≤ i ∧ i ≤ b ∧ (if right then T ≤ i else i ≤ A) ∧
      C.label (C.corner i) ≤ z - stride) ∧
    Tracks C A (sites v x) ∧ Reads C A (sites v x) ∧
    (∀ i j, a ≤ i → i ≤ A → T ≤ j → j ≤ b → C.corner i = C.corner j →
      C.label (C.corner i) < x → Exterior C E (z + stride) (C.corner i)) ∧
    (∀ i j, A < i → i < T → a ≤ j → j ≤ b → C.corner i = C.corner j →
      C.label (C.corner i) < x → A < j ∧ j < T) ∧
    z - 6 * r < m ∧ m ≤ z - 4 * r ∧ ReverseTree (16 * r) r B D v

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
