import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortBoundary

/-! An open traversal in the child bounds the ambient distance between its two boundary points. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V U : Type} {n : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour U} {A : ℕ} {shift : ℤ} {i j k : Fin n}

theorem Window.span_dist (h : Window C A shift c) (hc : C.successorGraph.Connected)
    (hf : Flux.first c i) {t : ℕ} (hr : Landing C (A + n) (z c i + shift) t)
    {N : ℕ} (hs : Span c i N) :
    C.successorGraph.dist (some (C.corner (A + i.val))) (some (C.corner t)) ≤ N := by
  obtain ⟨a, j, k, p, ha, ht, hk, _, hp, hw, he⟩ := hs
  have h₁ := (h.first hf).dist (h.first ha)
  rw [abs_sub_comm, add_sub_add_right_eq_sub] at h₁
  obtain ⟨s, hs⟩ := h.right_exists (first_le_start (target_first_wrap ht hk))
  have h₂ := hs.dist hr
  rw [add_sub_add_right_eq_sub] at h₂
  have h₃ := h.reach_right ht hk hs hp hw
  rw [offset_vertex, offset_vertex] at he
  have h₄ := hc.dist_triangle (u := some (C.corner (A + i.val)))
    (v := some (C.corner (A + a.val))) (w := some (C.corner t))
  have h₅ := hc.dist_triangle (u := some (C.corner (A + a.val)))
    (v := some (C.corner s)) (w := some (C.corner t))
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
