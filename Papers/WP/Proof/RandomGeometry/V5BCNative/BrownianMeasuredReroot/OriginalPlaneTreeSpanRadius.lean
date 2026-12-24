import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpanEdges

/-! Darts in a winding loop shorter than either pole shortcut avoid the extreme edges. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} {c : FiniteLabelledContour V n} {i j k : Fin n}
    {x y : Option V} {p : List (Dart n)} {r : ℝ} {L : ℤ}

theorem Twists.short_loop {N : ℕ} (h : Twists c (vertex c i) N)
    (ht : (N : ℤ) < 2 * (z c (start c) - z c i))
    (hb : (N : ℤ) < 2 * (z c i - c.contour.pointedLabel none)) :
    ∃ l : List (Dart n), Route c l (vertex c i) (vertex c i) ∧
      l.length ≤ N ∧ score c l ≠ 0 ∧ Safe c l := by
  have hbound (x : Option V) (hx : 2 * c.contour.successorGraph.dist (vertex c i) x ≤ N) :
      c.contour.pointedLabel none < c.contour.pointedLabel x ∧
      c.contour.pointedLabel x < z c (start c) := by
    have hl := label_lipschitz c (vertex c i) x
    have he : c.contour.pointedLabel (vertex c i) = z c i := rfl
    omega
  rcases h with h | h | ⟨l, hr, hn, he⟩
  · have ha : c.contour.pointedLabel (origin c) = z c (start c) := z_eq c (start c)
    exact ((hbound _ h).2.ne ha).elim
  · exact (lt_irrefl _ (hbound _ h).1).elim
  refine ⟨l, hr, hn, he, ?_⟩
  rintro ⟨j, b⟩ hd
  have h₁ := hr.dist_head hd
  have h₂ := hr.dist_tail hd
  have hj : 2 * c.contour.successorGraph.dist (vertex c i) (vertex c j) ≤ N := by
    cases b
    · exact h₁.trans hn
    · exact h₂.trans hn
  have hk : 2 * c.contour.successorGraph.dist (vertex c i) (c.edgeTarget j) ≤ N := by
    cases b
    · exact h₂.trans hn
    · exact h₁.trans hn
  refine ⟨(hbound _ hj).2.le, ?_⟩
  change ∃ k, c.target j = some k
  cases hu : c.target j with
  | none =>
    have := (hbound _ hk).1
    simp [edgeTarget, hu] at this
  | some k => exact ⟨k, rfl⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
