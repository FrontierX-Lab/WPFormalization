import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMongeCorner

/-! A nonzero dart current forces both endpoints to occur on the route. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}

def Occurs (c : FiniteLabelledContour V n) (l : List (Dart n)) (u v w : Option V) : Prop :=
  ∃ r s, l = r ++ s ∧ Route c r u w ∧ Route c s w v

theorem Route.occurs_start (h : Route c l u v) : Occurs c l u v u :=
  ⟨[], l, rfl, by rw [Route], h⟩

theorem Route.occurs_end (h : Route c l u v) : Occurs c l u v v :=
  ⟨l, [], (List.append_nil _).symm, h, by rw [Route]⟩

theorem Occurs.prepend {d : Dart n} {w : Option V} (hd : c.dartVertex d = u)
    (h : Occurs c l (c.dartVertex (dartFlip d)) v w) : Occurs c (d :: l) u v w := by
  obtain ⟨r, s, rfl, hr, hs⟩ := h
  exact ⟨d :: r, s, rfl, by rw [Route]; exact ⟨hd, hr⟩, hs⟩

theorem Route.occurs_at (h : Route c l u v) {d : Dart n} (hd : d ∈ l) :
    Occurs c l u v (c.dartVertex d) ∧ Occurs c l u v (c.dartVertex (dartFlip d)) := by
  induction l generalizing u with
  | nil => exact False.elim (by simp at hd)
  | cons e l ih =>
    have hh := h
    rw [Route] at hh
    obtain ⟨he, hl⟩ := hh
    rcases List.mem_cons.mp hd with rfl | ht
    · exact ⟨by rw [he]; exact h.occurs_start, hl.occurs_start.prepend he⟩
    exact ⟨(ih hl ht).1.prepend he, (ih hl ht).2.prepend he⟩

theorem Route.occurs_support (h : Route c l u v) {d : Dart n} (hd : current l d ≠ 0) :
    Occurs c l u v (c.dartVertex d) ∧ Occurs c l u v (c.dartVertex (dartFlip d)) := by
  rcases current_support hd with he | he
  · exact h.occurs_at he
  have hu := h.occurs_at he
  rwa [flip_flip, and_comm] at hu

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
