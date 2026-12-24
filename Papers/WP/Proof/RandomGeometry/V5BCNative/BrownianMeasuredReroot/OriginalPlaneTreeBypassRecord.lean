import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBypassAncestor

/-! Descent from a corner preceding the first record has zero charge. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} {c : FiniteLabelledContour V n} {i j k : Fin n}

theorem target_exists_of_lower (h : z c i < z c j) : ∃ k, c.target j = some k := by
  cases he : c.target j with
  | none =>
    have hm : z c j = c.contour.minimum := (c.target_eq_none_iff j).mp he
    exact (h.not_ge (hm.trans_le (c.contour.minimum_le _))).elim
  | some k => exact ⟨k, rfl⟩

theorem target_before (ht : c.target j = some k) (hji : j < i) (h : z c i < z c j) :
    j < k ∧ k ≤ i := by
  rcases target_order ht with ⟨hl, he⟩ | ⟨_, he⟩
  · refine ⟨hl, le_of_not_gt fun hi => ?_⟩
    have hh := he.2.2 i.val hji hi
    rw [z_eq, z_eq] at hh
    exact h.not_ge hh
  have hh := he.2.2 i.val hji (by omega)
  rw [z_eq, z_eq] at hh
  exact (h.not_ge hh).elim

theorem prepend_target {l : List (Dart n)} {x : Option V}
    (ht : c.target j = some k) (h : Route c l (some (c.vertex k)) x) :
    Route c ((j, false) :: l) (some (c.vertex j)) x := by
  rw [Route]
  refine ⟨rfl, ?_⟩
  change Route c l (c.edgeTarget j) x
  have he : c.edgeTarget j = some (c.vertex k) := by simp [edgeTarget, ht]
  rwa [he]

theorem prefix_descent {j : Fin n} (hf : first c i) (hi : j ≤ i)
    (hz : z c j ≤ z c (start c)) :
    ∃ p : List (Dart n), Route c p (some (c.vertex j)) (some (c.vertex i)) ∧
      (p.length : ℤ) = z c j - z c i ∧ score c p = 0 := by
  rcases hi.eq_or_lt with rfl | hji
  · exact ⟨[], by rw [Route], by simp, score_nil _⟩
  obtain ⟨k, ht⟩ := target_exists_of_lower (hf j hji)
  obtain ⟨hj, hk⟩ := target_before ht hji (hf j hji)
  have hl := target_level ht
  obtain ⟨p, hp, he, hh⟩ := prefix_descent hf hk (by omega)
  refine ⟨(j, false) :: p, prepend_target ht hp, by rw [List.length_cons]; omega, ?_⟩
  rw [score_cons, hh, add_zero]
  simp [charge, layer_of_target ht hz, hj.not_gt]
termination_by n - j.val
decreasing_by omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
