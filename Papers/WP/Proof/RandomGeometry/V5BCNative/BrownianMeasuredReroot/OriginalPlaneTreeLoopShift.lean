import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLoopBound

/-! Conjugation by a path leaves its signed winding unchanged. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N M : ℕ} {c : FiniteLabelledContour V n} {x y : Option V}

theorem score_conjugate (c : FiniteLabelledContour V n) (l r : List (Dart n)) :
    score c (l ++ r ++ back l) = score c r := by
  rw [score_add, score_add, score_back]
  ring

theorem Twists.shift (ht : Twists c x N)
    (hm : N + 2 * c.contour.successorGraph.dist y x ≤ M) : Twists c y M := by
  rcases ht with h | h | ⟨p, hp, hl, he⟩
  · have := c.repointed_successorGraph_connected.dist_triangle
      (u := y) (v := x) (w := origin c)
    exact Or.inl (by omega)
  · have := c.repointed_successorGraph_connected.dist_triangle
      (u := y) (v := x) (w := none)
    exact Or.inr (Or.inl (by omega))
  · obtain ⟨r, hr, hr'⟩ := shortest_route c y x
    refine Or.inr (Or.inr ⟨r ++ p ++ back r, (hr.append hp).append hr.reverse, ?_, ?_⟩)
    · rw [List.length_append, List.length_append, back_length, hr']
      omega
    · rwa [score_conjugate]

theorem Twists.between {u : Option V} {p q r : List (Dart n)}
    (hp : Route c p u x) (hq : Route c q u y) (hr : Route c r x y)
    (he : score c r ≠ score c q - score c p)
    (hm : p.length + q.length + r.length ≤ M) : Twists c u M := by
  refine Or.inr (Or.inr ⟨p ++ r ++ back q, (hp.append hr).append hq.reverse, ?_, ?_⟩)
  · rw [List.length_append, List.length_append, back_length]
    omega
  · rw [score_add, score_add, score_back]
    intro h
    exact he (by linarith)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
