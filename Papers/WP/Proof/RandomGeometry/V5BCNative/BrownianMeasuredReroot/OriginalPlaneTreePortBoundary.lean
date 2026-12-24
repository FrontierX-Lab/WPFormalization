import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortLift

/-! A wrapped edge instead lands on the right boundary at the first lower external label. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V U : Type} {n : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour U} {A : ℕ} {shift : ℤ} {i j k : Fin n}

theorem Window.right_exists (h : Window C A shift c) (hz : z c k ≤ z c (start c)) :
    ∃ t, Landing C (A + n) (z c k + shift) t := by
  have hm : c.contour.minimum ≤ z c k := c.contour.minimum_le _
  exact landing_exists (h.bottom.trans (by omega)) (by rw [h.end_label]; omega)

theorem Window.wrapped (h : Window C A shift c) (ht : c.target j = some k)
    (hk : k < j) {t : ℕ}
    (hr : Landing C (A + n) (z c k + shift) t) : C.IsSuccessorCorner (A + j.val) t := by
  have he := ((target_order ht).resolve_left fun hg => hk.not_ge hg.1.le).2
  have hv := target_level ht
  refine ⟨by have := hr.1; omega, ?_, ?_⟩
  · rw [hr.2.1, h.label]
    omega
  intro l hl hl'
  rw [h.label]
  rcases lt_or_ge l (A + n) with hn | hn
  · let u : Fin n := ⟨l - A, by omega⟩
    have hu : A + u.val = l := Nat.add_sub_of_le (by omega)
    have hw := he.2.2 u.val (by change j.val < l - A; omega)
      (by change l - A < k.val + n; omega)
    rw [z_eq, z_eq] at hw
    rw [← hu, h.label]
    omega
  have := hr.2.2 l hn hl'
  omega

theorem Window.reach_right (h : Window C A shift c)
    (ht : c.target j = some k) (hk : k < j) {t : ℕ}
    (hr : Landing C (A + n) (z c k + shift) t) {p : List (Dart n)}
    (hp : plain c p) (hw : Route c p (vertex c i) (vertex c j)) :
    C.successorGraph.dist (some (C.corner (A + i.val))) (some (C.corner t)) ≤ p.length + 1 := by
  obtain ⟨w, hv⟩ := h.walk hp hw
  have ha : C.successorGraph.Adj (send C A c (vertex c j)) (some (C.corner t)) := by
    rw [h.send_vertex]
    exact Or.inl ⟨_, _, rfl, rfl, h.wrapped ht hk hr⟩
  rw [← h.send_vertex]
  have he := C.successorGraph.dist_le (w.append (.cons ha .nil))
  simpa [hv] using he

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
