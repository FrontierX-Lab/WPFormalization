import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpanTrace

/-! Conversely a crossing closes to a loop with exactly the prescribed cost. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} {c : FiniteLabelledContour V n} {i j k : Fin n}
    {x y : Option V} {p : List (Dart n)} {r : ℝ} {L : ℤ}

theorem first_le_start (h : first c i) : z c i ≤ z c (start c) := by
  rcases (show start c ≤ i from Nat.zero_le _).eq_or_lt with he | ht
  · exact le_of_eq (congrArg (z c) he.symm)
  exact (h _ ht).le

theorem first_between (hi : first c i) (hj : first c j) :
    ∃ p : List (Dart n), Route c p (vertex c i) (vertex c j) ∧
      (p.length : ℤ) = offset c i (vertex c j) ∧ score c p = 0 := by
  rcases lt_trichotomy i j with hl | rfl | hr
  · obtain ⟨p, hp, he, hh⟩ := prefix_descent hj hl.le (first_le_start hi)
    refine ⟨p, hp, ?_, hh⟩
    rw [offset_vertex, abs_of_neg (sub_neg.mpr (hj _ hl)), he]
    omega
  · exact ⟨[], by rw [Route], by simp [offset_self], score_nil _⟩
  obtain ⟨p, hp, he, hh⟩ := prefix_descent hi hr.le (first_le_start hj)
  refine ⟨back p, hp.reverse, ?_, by rw [score_back, hh, neg_zero]⟩
  rw [back_length, offset_vertex, abs_of_pos (sub_pos.mpr (hi _ hr)), he]

theorem Span.twists {N : ℕ} (h : Span c i N) (hi : first c i) :
    Twists c (vertex c i) N := by
  obtain ⟨a, j, k, p, ha, ht, hk, hz, hp, hr, he⟩ := h
  obtain ⟨l, hl, hl', hl''⟩ := first_between hi ha
  obtain ⟨q, hq, hq', hq''⟩ := first_between hi (target_first_wrap ht hk)
  have hj : Route c [(j, false)] (vertex c j) (vertex c k) :=
    prepend_target ht (by rw [Route]; rfl)
  apply Twists.between hl hq (hr.append hj)
  · rw [score_add, hp.zero, score_cons, score_nil, hq'', hl'']
    simp [charge, layer_of_target ht hz, hk]
  rw [List.length_append, List.length_singleton]
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
