import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFlowReverse

/-! Dart lists specify routes with all choices of parallel edges retained. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} (c : FiniteLabelledContour V n)

def Route : List (Dart n) → Option V → Option V → Prop
  | [], x, y => x = y
  | d :: l, x, y => c.dartVertex d = x ∧ Route l (c.dartVertex (dartFlip d)) y

def back (l : List (Dart n)) : List (Dart n) := l.reverse.map dartFlip

theorem back_length (l : List (Dart n)) : (back l).length = l.length := by simp [back]

variable {c} {l r : List (Dart n)} {x y u : Option V}

theorem Route.append (hl : Route c l x y) (hr : Route c r y u) : Route c (l ++ r) x u := by
  induction l generalizing x with
  | nil => rw [Route] at hl; rwa [List.nil_append, hl]
  | cons d l ih =>
    rw [Route] at hl
    rw [List.cons_append, Route]
    exact ⟨hl.1, ih hl.2⟩

theorem Route.reverse (hl : Route c l x y) : Route c (back l) y x := by
  induction l generalizing x with
  | nil => rw [Route] at hl; rw [hl]; exact (show Route c [] y y from by rw [Route])
  | cons d l ih =>
    rw [Route] at hl
    rw [back, List.reverse_cons, List.map_append]
    apply (ih hl.2).append
    simp only [List.map_cons, List.map_nil, Route, flip_flip, hl.1, and_self]

theorem dart_dist (c : FiniteLabelledContour V n) (d : Dart n) :
    c.contour.successorGraph.dist (c.dartVertex d) (c.dartVertex (dartFlip d)) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr ((c.adjacent_iff_exists_dart _ _).mpr ⟨d, rfl, rfl⟩)

theorem Route.dist_le (hl : Route c l x y) :
    c.contour.successorGraph.dist x y ≤ l.length := by
  induction l generalizing x with
  | nil => rw [Route] at hl; simp [hl]
  | cons d l ih =>
    rw [Route] at hl
    have ht := c.repointed_successorGraph_connected.dist_triangle
      (u := x) (v := c.dartVertex (dartFlip d)) (w := y)
    rw [← hl.1, dart_dist] at ht
    rw [← hl.1, List.length_cons]
    have := ih hl.2
    omega

theorem route_of_walk (p : c.contour.successorGraph.Walk x y) :
    ∃ l : List (Dart n), Route c l x y ∧ l.length = p.length := by
  induction p with
  | nil => exact ⟨[], by rw [Route], rfl⟩
  | cons h _ ih =>
    obtain ⟨l, hr, hl⟩ := ih
    obtain ⟨d, hd, he⟩ := (c.adjacent_iff_exists_dart _ _).mp h
    exact ⟨d :: l, by rw [Route, he]; exact ⟨hd, hr⟩, by
      rw [List.length_cons, SimpleGraph.Walk.length_cons, hl]⟩

theorem shortest_route (c : FiniteLabelledContour V n) (x y : Option V) :
    ∃ l : List (Dart n), Route c l x y ∧ l.length = c.contour.successorGraph.dist x y := by
  obtain ⟨p, hp⟩ := c.repointed_successorGraph_connected.exists_walk_length_eq_dist x y
  obtain ⟨l, h, hl⟩ := route_of_walk p
  exact ⟨l, h, hl.trans hp⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
