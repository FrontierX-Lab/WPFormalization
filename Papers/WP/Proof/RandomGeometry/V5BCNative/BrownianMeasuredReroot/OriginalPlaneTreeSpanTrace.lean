import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpanLift

/-! A short loop of nonzero winding yields a traversal with no increase in cost. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} {c : FiniteLabelledContour V n} {i j k : Fin n}
    {x y : Option V} {p : List (Dart n)} {r : ℝ} {L : ℤ}

theorem Route.trace (h : Route c p x (vertex c i)) (hf : first c i) (hs : Safe c p) :
    TraceSide c i x p.length (score c p) := by
  induction p generalizing x with
  | nil =>
    rw [Route] at h
    rw [h, score_nil]
    exact Or.inr (Or.inl ⟨rfl, FromLeft.refl hf (by simp [offset_self])⟩)
  | cons d p ih =>
    obtain ⟨hz, k, ht⟩ := hs d List.mem_cons_self
    have hl := h.offset_le
    rw [Route] at h
    have hh := ih h.2 (fun _ hu => hs _ (List.mem_cons_of_mem _ hu))
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, ← h.1] at hl
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, ← h.1, score_cons]
    exact hh.step ht hz h.2.offset_le hl

theorem Route.span (h : Route c p (vertex c i) (vertex c i))
    (hf : first c i) (hs : Safe c p) (he : score c p ≠ 0) :
    Span c i p.length := by
  have ht := h.trace hf hs
  rcases ht with h | ⟨h, _⟩ | ⟨_, h⟩
  · rwa [offset_self, add_zero] at h
  · exact (he h).elim
  · simpa only [offset_self, add_zero] using h.hit hf

theorem Twists.span {N : ℕ} (h : Twists c (vertex c i) N) (hf : first c i)
    (ht : (N : ℤ) < 2 * (z c (start c) - z c i))
    (hb : (N : ℤ) < 2 * (z c i - c.contour.pointedLabel none)) :
    Span c i N := by
  obtain ⟨l, hr, hn, he, hs⟩ := h.short_loop ht hb
  exact (hr.span hf hs he).mono (by omega)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
