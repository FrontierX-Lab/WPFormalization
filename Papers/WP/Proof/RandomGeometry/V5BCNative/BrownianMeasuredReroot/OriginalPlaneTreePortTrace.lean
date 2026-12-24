import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortAngle

/-! The left entrance is a record. The remaining suffix determines a wrapped exit edge. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V U : Type} {n : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour U} {A : ℕ} {shift : ℤ} {i j k : Fin n}
variable {u v M N : ℕ}

theorem Window.entrance (h : Window C A shift c) (hu : u < A + n)
    (hl : Landing C A (c.contour.pointedLabel none + M + shift) u) :
    AtHeight c (index c A u) M := by
  have he := h.index_label hl.1 hu
  have hf := hl.2.1
  refine ⟨?_, by omega⟩
  intro i hi
  have hx := index_shift c hl.1 hu
  have hv := hl.2.2 (A + i.val) (by omega) (by omega)
  rw [h.label] at hv
  omega

theorem Window.exit (h : Window C A shift c) (hv : A ≤ v) (hv' : v < A + n)
    (hmin : ∀ j, v ≤ j → j < A + n → C.label (C.corner v) ≤ C.label (C.corner j))
    (he : C.label (C.corner v) = c.contour.pointedLabel none + N + 1 + shift) (hn : 0 < N) :
    ∃ k, c.target (index c A v) = some k ∧ k < index c A v ∧ AtHeight c k N := by
  have hz := h.index_label hv hv'
  have hl : c.contour.minimum < z c (index c A v) := by
    rw [CyclicLabelledContour.pointedLabel] at he
    omega
  obtain ⟨d, hd⟩ := c.contour.minimum_attained
  obtain ⟨i, rfl⟩ := c.visits d
  obtain ⟨k, hk⟩ := target_exists_of_lower (show z c i < z c (index c A v) from hd.trans_lt hl)
  have hh := target_level hk
  rcases target_order hk with ⟨h₁, _⟩ | ⟨h₁, _⟩
  · have hx := index_shift c hv hv'
    have hu := hmin (A + k.val) (by omega) (by omega)
    rw [h.label] at hu
    omega
  exact ⟨k, hk, h₁, target_first_wrap hk h₁, by omega⟩

theorem Window.point_dist (h : Window C A shift c) (hc : C.successorGraph.Connected)
    {l r : ℕ}
    (hl : Landing C A (c.contour.pointedLabel none + N + shift) l)
    (hr : Landing C (A + n) (c.contour.pointedLabel none + N + shift) r)
    (h₀ : z c (start c) = 0) (hn : 0 < N) (hh : c.contour.minimum ≤ -(N : ℤ)) :
    C.successorGraph.dist (some (C.corner l)) (some (C.corner r)) ≤ 2 * N := by
  obtain ⟨i, hi⟩ := first_at_height h₀ hn hh
  rw [← hi.2] at hl hr
  rw [hl.unique (h.first hi.1)]
  have hd := h.bottom_dist hc hi.1 hr
  have := hi.2
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
