import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpanReach

/-! At a seam edge, adjacent opposite crossings cancel or exhibit an actual open traversal. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} {c : FiniteLabelledContour V n} {i j k : Fin n}
    {x y : Option V} {p : List (Dart n)} {r : ℝ} {L : ℤ}

theorem TraceSide.forward (h : TraceSide c i (vertex c k) L r)
    (ht : c.target j = some k) (hk : k < j) (hz : z c j ≤ z c (start c))
    (h₁ : offset c i (vertex c k) ≤ L)
    (h₂ : offset c i (vertex c k) ≤ 1 + offset c i (vertex c j)) :
    TraceSide c i (vertex c j) (L + 1) (charge c (j, false) + r) := by
  have he : charge c (j, false) = 1 := by simp [charge, layer_of_target ht hz, hk]
  rcases h with h | ⟨rfl, _⟩ | ⟨_, ha⟩
  · exact Or.inl (h.mono (by omega))
  · exact Or.inr (Or.inr ⟨by rw [he, add_zero], FromRight.refl ht hk hz (by omega)⟩)
  · exact Or.inl ((ha.hit (target_first_wrap ht hk)).mono (by omega))

theorem TraceSide.backward (h : TraceSide c i (vertex c j) L r)
    (ht : c.target j = some k) (hk : k < j) (hz : z c j ≤ z c (start c))
    (h₁ : offset c i (vertex c k) ≤ L + 1)
    (h₂ : offset c i (vertex c j) ≤ 1 + offset c i (vertex c k)) :
    TraceSide c i (vertex c k) (L + 1) (charge c (j, true) + r) := by
  have he : charge c (j, true) = -1 := by simp [charge, layer_of_target ht hz, hk]
  rcases h with h | ⟨_, ha⟩ | ⟨rfl, _⟩
  · exact Or.inl (h.mono (by omega))
  · exact Or.inl (ha.hit ht hk hz)
  · exact Or.inr (Or.inl ⟨by rw [he, neg_add_cancel],
      FromLeft.refl (target_first_wrap ht hk) h₁⟩)

theorem TraceSide.step {d : Dart n}
    (h : TraceSide c i (c.dartVertex (dartFlip d)) L r)
    (ht : c.target d.1 = some k) (hz : z c d.1 ≤ z c (start c))
    (h₁ : offset c i (c.dartVertex (dartFlip d)) ≤ L)
    (h₂ : offset c i (c.dartVertex d) ≤ L + 1) :
    TraceSide c i (c.dartVertex d) (L + 1) (charge c d + r) := by
  rcases target_order ht with ⟨hjk, _⟩ | ⟨hkj, _⟩
  · exact h.ordinary ht hjk hz
  have hs := step_offset c i d
  rcases d with ⟨j, b⟩
  have he : c.edgeTarget j = vertex c k := by
    change c.target j = some k at ht
    simp [edgeTarget, ht, vertex]
  cases b with
  | false =>
    change TraceSide c i (c.edgeTarget j) L r at h
    change offset c i (c.edgeTarget j) ≤ L at h₁
    change offset c i (c.edgeTarget j) ≤ 1 + offset c i (vertex c j) at hs
    rw [he] at h h₁ hs
    exact h.forward ht hkj hz h₁ hs
  | true =>
    change TraceSide c i (c.edgeTarget j) (L + 1) _
    change offset c i (c.edgeTarget j) ≤ L + 1 at h₂
    change offset c i (vertex c j) ≤ 1 + offset c i (c.edgeTarget j) at hs
    rw [he] at h₂ hs ⊢
    exact h.backward ht hkj hz h₂ hs

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
