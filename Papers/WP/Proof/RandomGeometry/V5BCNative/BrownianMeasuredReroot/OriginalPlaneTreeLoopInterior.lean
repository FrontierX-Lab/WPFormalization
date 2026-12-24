import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLoopTransport

/-! A closed route shorter than a return trip to either pole avoids both. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} {c : FiniteLabelledContour V n} {x y : Option V}
    {l r : List (Dart n)}

theorem Route.split (h : Route c (l ++ r) x y) :
    ∃ u, Route c l x u ∧ Route c r u y := by
  induction l generalizing x with
  | nil => exact ⟨x, by rw [Route], h⟩
  | cons d l ih =>
    rw [List.cons_append, Route] at h
    obtain ⟨u, hl, hr⟩ := ih h.2
    exact ⟨u, by rw [Route]; exact ⟨h.1, hl⟩, hr⟩

theorem Route.dist_head {d : Dart n} (h : Route c l x x) (hd : d ∈ l) :
    2 * c.contour.successorGraph.dist x (c.dartVertex d) ≤ l.length := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hd
  obtain ⟨u, hp, hq⟩ := h.split
  have ha := hp.dist_le
  have hb := hq.dist_le
  rw [Route] at hq
  rw [hq.1, List.length_append]
  rw [SimpleGraph.dist_comm] at hb
  omega

theorem Route.dist_tail {d : Dart n} (h : Route c l x x) (hd : d ∈ l) :
    2 * c.contour.successorGraph.dist x (c.dartVertex (dartFlip d)) ≤ l.length := by
  rw [← back_length l]
  apply h.reverse.dist_head
  exact List.mem_map.mpr ⟨d, List.mem_reverse.mpr hd, rfl⟩

theorem Route.inside (h : Route c l x x)
    (h₀ : l.length < 2 * c.contour.successorGraph.dist x (origin c))
    (h₁ : l.length < 2 * c.contour.successorGraph.dist x none) :
    interior c (current l) := by
  intro d hd
  by_contra hu
  have hb : 2 * c.contour.successorGraph.dist x (c.dartVertex d) ≤ l.length := by
    rcases current_support hu with he | he
    · exact h.dist_head he
    · simpa only [flip_flip] using h.dist_tail he
  rcases hd with he | he
  · rw [he] at hb
    exact h₀.not_ge hb
  · rw [he] at hb
    exact h₁.not_ge hb

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
