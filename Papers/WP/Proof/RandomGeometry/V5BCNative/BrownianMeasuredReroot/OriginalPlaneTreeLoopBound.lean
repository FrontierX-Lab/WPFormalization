import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLoopInterior

/-! The bounded-length winding property includes the two endpoint shortcuts. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {U V : Type} {l n m : ℕ} {a : FiniteLabelledContour U l} {A : a.OppositeCornerPairing}
    {c : FiniteLabelledContour V n} {C : c.OppositeCornerPairing}
    {e : Dart l ≃ Dart n} {φ : Option U ≃ Option V} {r : List (Dart l)} {x y : Option U}

def Twists (c : FiniteLabelledContour V n) (x : Option V) (N : ℕ) : Prop :=
  2 * c.contour.successorGraph.dist x (origin c) ≤ N ∨
  2 * c.contour.successorGraph.dist x none ≤ N ∨
  ∃ l : List (Dart n), Route c l x x ∧ l.length ≤ N ∧ score c l ≠ 0

theorem Twists.mono {N M : ℕ} (h : Twists a x N) (hm : N ≤ M) : Twists a x M := by
  rcases h with h | h | ⟨p, hp, hl, he⟩
  · exact Or.inl (h.trans hm)
  · exact Or.inr (Or.inl (h.trans hm))
  · exact Or.inr (Or.inr ⟨p, hp, hl.trans hm, he⟩)

theorem Twists.swap (h : Alignment a A c C e φ)
    (h₀ : φ (origin a) = none) (h₁ : φ none = origin c)
    (hl : l = 2 * m) (hu : Nat.card U = m + 1)
    (hn : n = 2 * m) (hv : Nat.card V = m + 1)
    {N : ℕ} (ht : Twists a x N) : Twists c (φ x) N := by
  unfold Twists
  rw [← h₀, ← h₁, h.2.2.2, h.2.2.2]
  by_cases hb : 2 * a.contour.successorGraph.dist x none ≤ N
  · exact Or.inl hb
  by_cases ha : 2 * a.contour.successorGraph.dist x (origin a) ≤ N
  · exact Or.inr (Or.inl ha)
  obtain ⟨p, hp, hp', he⟩ := (ht.resolve_left ha).resolve_left hb
  have hi := hp.inside (hp'.trans_lt (lt_of_not_ge ha)) (hp'.trans_lt (lt_of_not_ge hb))
  refine Or.inr (Or.inr ⟨p.map e, hp.transport h, by rw [List.length_map]; exact hp', ?_⟩)
  rw [hp.score_transport h h₀ h₁ hl hu hn hv hi]
  exact neg_ne_zero.mpr he

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
