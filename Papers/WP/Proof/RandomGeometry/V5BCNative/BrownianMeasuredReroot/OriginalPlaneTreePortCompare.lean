import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortBottom

/-! Translate the two-level traversal estimate to the distances of the parent graph. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V U : Type} {n : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour U} {A : ℕ} {shift : ℤ} {i j k : Fin n}

theorem Window.through (h : Window C A shift c) (hc : C.successorGraph.Connected)
    (hf : Flux.first c i) {t : ℕ} (hr : Landing C (A + n) (z c i + shift) t)
    {N : ℕ} (hs : Through c i N) :
    C.successorGraph.dist (some (C.corner (A + i.val))) (some (C.corner t)) ≤ N := by
  rcases hs with hs | hs
  · have := h.bottom_dist hc hf hr
    omega
  exact h.span_dist hc hf hr hs

theorem Window.compare (h : Window C A shift c) (hc : C.successorGraph.Connected)
    {H Q B M N : ℕ} (hg : ReverseGrowth c H Q B) (h₀ : z c (start c) = 0)
    (hq : 0 < Q) (hq' : Q ≤ H) (hh : c.contour.minimum ≤ -2 * (H : ℤ))
    {l r : ℕ} (hl : Landing C A (c.contour.pointedLabel none + Q + shift) l)
    (hr : Landing C (A + n) (c.contour.pointedLabel none + Q + shift) r)
    (ha : AtHeight c i M) (ht : c.target j = some k)
    (hk : k < j) (hz : z c j ≤ z c (start c)) (hk' : AtHeight c k N)
    (hm : M ≤ H) (hn : N ≤ H) {p : List (Dart n)}
    (hp : plain c p) (hw : Route c p (vertex c i) (vertex c j)) :
    C.successorGraph.dist (some (C.corner l)) (some (C.corner r)) + M + N ≤
      p.length + 1 + 2 * Q + B := by
  obtain ⟨u, hu⟩ := first_at_height h₀ hq (by omega)
  rw [← hu.2] at hl hr
  rw [hl.unique (h.first hu.1)]
  obtain ⟨d, hd, he⟩ := hg.match_cost h₀ hq hq' hh hu ha ht hk hz hk' hm hn hp hw
  have := h.through hc hu.1 hr hd
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
