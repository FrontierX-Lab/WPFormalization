import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMongePass

/-! Closing a traversal along the seam gives the signed current in either direction. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}

theorem current_append (l q : List (Dart n)) (d : Dart n) :
    current (l ++ q) d = current l d + current q d := by
  induction l with
  | nil => simp [current]
  | cons i l ih => simp only [List.cons_append, current, ih, add_assoc]

theorem current_back (l : List (Dart n)) (d : Dart n) :
    current (back l) d = -current l d := by
  induction l with
  | nil => simp [back, current]
  | cons i l ih =>
    rw [back, List.reverse_cons, List.map_append, ← back, current_append, ih]
    simp only [List.map_cons, List.map_nil, current, flip_flip]
    ring

theorem first_plain (hi : first c i) (hj : first c j) :
    ∃ r, Route c r (vertex c i) (vertex c j) ∧ plain c r ∧
      (r.length : ℤ) = |z c j - z c i| ∧
      ∀ d, current r (d, false) = chargeAt c (z c j) d - chargeAt c (z c i) d := by
  rcases le_total (z c j) (z c i) with h | h
  · obtain ⟨r, hr, hp, hl, hf⟩ := first_steps hi hj h
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact ⟨r, hr, hp, hl, hf⟩
  obtain ⟨r, hr, hp, hl, hf⟩ := first_steps hj hi h
  refine ⟨back r, hr.reverse, hp.back, ?_, fun d => ?_⟩
  · rw [back_length, hl, abs_of_nonneg (sub_nonneg.mpr h)]
  rw [current_back, hf, neg_sub]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
