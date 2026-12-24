import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLoopTrace

/-! The signed count of wrapped edges is additive under concatenation. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} (c : FiniteLabelledContour V n)

def charge (d : Dart n) : ℝ :=
  if d.1 ∈ layers c (z c (start c)) then (if d.2 then -1 else 1) else 0

def score (l : List (Dart n)) : ℝ := winding c (current l)

theorem charge_flip (d : Dart n) : charge c (dartFlip d) = -charge c d := by
  rcases d with ⟨i, b⟩
  cases b <;> simp [charge, dartFlip] <;> split <;> simp

theorem score_nil : score c [] = 0 := by simp [score, winding, current]

theorem score_cons (d : Dart n) (l : List (Dart n)) :
    score c (d :: l) = charge c d + score c l := by
  rcases d with ⟨i, b⟩
  cases b <;> simp [score, winding, current, charge, Finset.sum_add_distrib, dartFlip]
  split <;> simp

theorem score_add (l r : List (Dart n)) : score c (l ++ r) = score c l + score c r := by
  induction l with
  | nil => rw [List.nil_append, score_nil, zero_add]
  | cons d l ih => rw [List.cons_append, score_cons, score_cons, ih, add_assoc]

theorem score_back (l : List (Dart n)) : score c (back l) = -score c l := by
  induction l with
  | nil => simp [back, score_nil]
  | cons d l ih =>
    rw [back, List.reverse_cons, List.map_append, ← back, score_add, ih,
      List.map_cons, List.map_nil, score_cons, score_nil, charge_flip, score_cons]
    ring

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
