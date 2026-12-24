import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLoopCharge

/-! Transport of routes and their currents across a rotation-preserving exchange. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {U V : Type} {l n m : ℕ} {a : FiniteLabelledContour U l} {A : a.OppositeCornerPairing}
    {c : FiniteLabelledContour V n} {C : c.OppositeCornerPairing}
    {e : Dart l ≃ Dart n} {φ : Option U ≃ Option V} {r : List (Dart l)} {x y : Option U}

theorem Route.transport (h : Alignment a A c C e φ) (hr : Route a r x y) :
    Route c (r.map e) (φ x) (φ y) := by
  induction r generalizing x with
  | nil => rw [Route] at hr; rw [List.map_nil, Route, hr]
  | cons d r ih =>
    rw [Route] at hr
    rw [List.map_cons, Route, ← h.2.1, ← h.2.2.1, ← h.2.2.1, hr.1]
    exact ⟨rfl, ih hr.2⟩

theorem current_transport (h : Alignment a A c C e φ) (r : List (Dart l)) :
    current (r.map e) = current r ∘ e.symm := by
  funext d
  obtain ⟨i, rfl⟩ := e.surjective d
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  induction r with
  | nil => rfl
  | cons u r ih =>
    simp only [List.map_cons, current, ← h.2.1, Equiv.apply_eq_iff_eq, ih]

theorem Route.score_transport (h : Alignment a A c C e φ)
    (h₀ : φ (origin a) = none) (h₁ : φ none = origin c)
    (hl : l = 2 * m) (hu : Nat.card U = m + 1)
    (hn : n = 2 * m) (hv : Nat.card V = m + 1)
    (hr : Route a r x x) (hi : interior a (current r)) :
    score c (r.map e) = -score a r := by
  rw [score, current_transport h]
  exact winding_reverse h.symm (e := e.symm) (by rw [← h₁, Equiv.symm_apply_apply])
    (by rw [← h₀, Equiv.symm_apply_apply]) hn hv hl hu hr.closed hi

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
