import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortTail

/-! The two sides meet at the first label below the child minimum, or at the global pole. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V U : Type} {n : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour U} {A : ℕ} {shift : ℤ} {i j k : Fin n}

theorem Window.bottom_dist (h : Window C A shift c) (hc : C.successorGraph.Connected)
    (hf : Flux.first c i) {t : ℕ} (hr : Landing C (A + n) (z c i + shift) t) :
    (C.successorGraph.dist (some (C.corner (A + i.val))) (some (C.corner t)) : ℤ) ≤
      2 * (z c i - c.contour.pointedLabel none) := by
  have hm : c.contour.minimum ≤ z c i := c.contour.minimum_le _
  have hx : c.contour.minimum ≤ z c (start c) := c.contour.minimum_le _
  rw [CyclicLabelledContour.pointedLabel]
  rcases h.bottom.eq_or_lt with he | he
  · have hl := C.successorGraph_dist_point (C.corner (A + i.val))
    have hr' := C.successorGraph_dist_point (C.corner t)
    rw [h.label, he] at hl
    rw [hr.2.1, he] at hr'
    have ht := hc.dist_triangle (u := some (C.corner (A + i.val))) (v := none)
      (w := some (C.corner t))
    rw [SimpleGraph.dist_comm (u := none)] at ht
    omega
  let y := c.contour.minimum - 1 + shift
  obtain ⟨u, hu⟩ := landing_exists (show C.minimum ≤ y by unfold y; omega)
    (A := A + n) (by rw [h.end_label]; unfold y; omega)
  have hu' : Landing C A y u := by
    refine ⟨(Nat.le_add_right _ _).trans hu.1, hu.2.1, ?_⟩
    intro k hk hk'
    rcases lt_or_ge k (A + n) with h₁ | h₁
    · let j : Fin n := ⟨k - A, by omega⟩
      have hj : A + j.val = k := Nat.add_sub_of_le hk
      have hp : c.contour.minimum ≤ z c j := c.contour.minimum_le _
      rw [← hj, h.label]
      unfold y
      omega
    exact hu.2.2 k h₁ hk'
  have h₁ := (h.first hf).dist hu'
  have h₂ := hr.dist hu
  have h₃ := hc.dist_triangle (u := some (C.corner (A + i.val))) (v := some (C.corner u))
    (w := some (C.corner t))
  rw [SimpleGraph.dist_comm (u := some (C.corner u))] at h₃
  have hy : 0 ≤ z c i + shift - y := by unfold y; omega
  rw [abs_of_nonneg hy] at h₁ h₂
  unfold y at *
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
