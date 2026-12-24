import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpanCrossing

/-! Tracing back across an ordinary dart preserves the side of the next boundary hit. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} {c : FiniteLabelledContour V n} {i j k : Fin n}
    {x y : Option V} {p : List (Dart n)} {r : ℝ} {L : ℤ}

theorem FromLeft.refl (h : first c j) (hl : offset c i (vertex c j) ≤ L) :
    FromLeft c i (vertex c j) L :=
  ⟨j, [], h, plain.nil _, by rw [Route], by simpa using hl⟩

theorem FromRight.refl (ht : c.target j = some k) (hk : k < j) (hz : z c j ≤ z c (start c))
    (hl : 1 + offset c i (vertex c k) ≤ L) : FromRight c i (vertex c j) L :=
  ⟨j, k, [], ht, hk, hz, plain.nil _, by rw [Route], by simpa using hl⟩

theorem FromLeft.cons {d : Dart n} (h : FromLeft c i (c.dartVertex (dartFlip d)) L)
    (ht : c.target d.1 = some k) (hk : d.1 < k) :
    FromLeft c i (c.dartVertex d) (L + 1) := by
  obtain ⟨a, p, ha, hp, hr, he⟩ := h
  exact ⟨a, d :: p, ha, hp.cons ht hk, by rw [Route]; exact ⟨rfl, hr⟩, by
    rw [List.length_cons]; omega⟩

theorem FromRight.cons {d : Dart n} (h : FromRight c i (c.dartVertex (dartFlip d)) L)
    (ht : c.target d.1 = some k) (hk : d.1 < k) :
    FromRight c i (c.dartVertex d) (L + 1) := by
  obtain ⟨a, b, p, ha, hb, hz, hp, hr, he⟩ := h
  exact ⟨a, b, d :: p, ha, hb, hz, hp.cons ht hk, by rw [Route]; exact ⟨rfl, hr⟩, by
    rw [List.length_cons]; omega⟩

theorem TraceSide.ordinary {d : Dart n}
    (h : TraceSide c i (c.dartVertex (dartFlip d)) L r)
    (ht : c.target d.1 = some k) (hk : d.1 < k) (hz : z c d.1 ≤ z c (start c)) :
    TraceSide c i (c.dartVertex d) (L + 1) (charge c d + r) := by
  have he : charge c d = 0 := by simp [charge, layer_of_target ht hz, hk.not_gt]
  rw [he, zero_add]
  rcases h with h | ⟨h, ha⟩ | ⟨h, ha⟩
  · exact Or.inl (h.mono (by have := step_offset c i d; omega))
  · exact Or.inr (Or.inl ⟨h, ha.cons ht hk⟩)
  · exact Or.inr (Or.inr ⟨h, ha.cons ht hk⟩)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
