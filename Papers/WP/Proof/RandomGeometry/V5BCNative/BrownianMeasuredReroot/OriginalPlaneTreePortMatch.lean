import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortTrace

/-! An arbitrary internal path pays the ambient two-sided distance and both vertical legs. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V U : Type} {n : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour U} {A : ℕ} {shift : ℤ} {i j k : Fin n}

theorem Window.cost (h : Window C A shift c) (hc : C.successorGraph.Connected)
    {H Q B M N P : ℕ} (hg : ReverseGrowth c H Q B) (h₀ : z c (start c) = 0)
    (hq : 0 < Q) (hq' : Q ≤ H) (hh : c.contour.minimum ≤ -2 * (H : ℤ))
    {l r : ℕ} (hl : Landing C A (c.contour.pointedLabel none + Q + shift) l)
    (hr : Landing C (A + n) (c.contour.pointedLabel none + Q + shift) r)
    {s t : ℕ → ℕ} (hp : Inside C A n P s t)
    (hs : Landing C A (c.contour.pointedLabel none + M + shift) (s 0))
    (ht : C.label (C.corner (t P)) = c.contour.pointedLabel none + N + 1 + shift)
    (hmin : ∀ j, t P ≤ j → j < A + n → C.label (C.corner (t P)) ≤ C.label (C.corner j))
    (hm : M ≤ H) (hn : N ≤ H) :
    C.successorGraph.dist (some (C.corner l)) (some (C.corner r)) + M + N ≤
      P + 1 + 2 * Q + B := by
  obtain ⟨p, hplain, hw, he⟩ := h.index_path hp
  have ha := h.entrance (hp.1 _ (Nat.zero_le _)).2.1 hs
  obtain ⟨_, _, hu, hv, _⟩ := hp.1 P le_rfl
  have hz := h.index_label hu hv
  rcases Nat.eq_zero_or_pos N with rfl | hn'
  · have hd := h.point_dist hc hl hr h₀ hq (by omega)
    have hy := hw.offset_le
    rw [offset_vertex] at hy
    have hx := ha.2
    have := le_abs_self (z c (index c A (s 0)) - z c (index c A (t P)))
    omega
  obtain ⟨k, hk, hk', hk''⟩ := h.exit hu hv hmin ht hn'
  have hc' : z c (index c A (t P)) ≤ z c (start c) := by
    rw [CyclicLabelledContour.pointedLabel] at ht
    omega
  rw [← he]
  exact h.compare hc hg h₀ hq hq' hh hl hr ha hk hk' hc' hk'' hm hn hplain hw

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
