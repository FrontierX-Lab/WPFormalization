import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMongeIntersect

/-! Normalize the left endpoint and bound the remaining offset of a short traversal. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}
variable {H Q B L M N D : ℕ} {d e t : Fin n}

theorem plain.append (hl : plain c l) (hq : plain c q) : plain c (l ++ q) := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact hl d h
  · exact hq d h

theorem base_height (hf : first c i) :
    ∃ D, AtHeight c i D ∧ 0 < D := by
  have hh : c.contour.minimum ≤ z c i := c.contour.minimum_le _
  refine ⟨(z c i - c.contour.pointedLabel none).toNat, ⟨hf, ?_⟩, ?_⟩ <;>
    rw [CyclicLabelledContour.pointedLabel] <;> omega

theorem Traversal.gap (g : Traversal c l a j k)
    (ha : AtHeight c a M) (hk : AtHeight c k N) :
    |(N : ℤ) - M| ≤ (l.length : ℤ) + 1 := by
  have hu : Route c [(j, false)] (vertex c j) (vertex c k) :=
    prepend_target g.2.1 (by rw [Route]; rfl)
  have hv := (g.2.2.2.2.append hu).offset_le
  rw [offset_vertex, List.length_append, List.length_singleton, Nat.cast_add,
    Nat.cast_one, ha.2, hk.2, add_sub_add_left_eq_sub, abs_sub_comm] at hv
  exact hv

theorem normalize_reference (hh : Span c i L) (hi : AtHeight c i Q)
    (hl : L < 2 * Q) : ∃ (q : List (Dart n)) (d e : Fin n) (D : ℕ),
      Traversal c q i d e ∧ AtHeight c e D ∧ D < 2 * Q ∧
      (q.length : ℤ) + 1 + |(D : ℤ) - Q| ≤ L := by
  obtain ⟨a, d, e, r, ha, ht, he, _, hp, hr, hn⟩ := hh
  obtain ⟨l, hx, hs, hu, _⟩ := first_plain hi.1 ha
  obtain ⟨D, hD, _⟩ := base_height (target_first_wrap ht he)
  have g : Traversal c (l ++ r) i d e :=
    ⟨hi.1, ht, he, hs.append hp, hx.append hr⟩
  have hc : ((l ++ r).length : ℤ) + 1 + |(D : ℤ) - Q| ≤ L := by
    rw [offset_vertex, offset_vertex, ← hu, hD.2, hi.2, add_sub_add_left_eq_sub] at hn
    rw [List.length_append, Nat.cast_add]
    exact hn
  have hg := g.gap hi hD
  have := le_abs_self ((D : ℤ) - Q)
  exact ⟨_, d, e, D, g, hD, by omega, hc⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
