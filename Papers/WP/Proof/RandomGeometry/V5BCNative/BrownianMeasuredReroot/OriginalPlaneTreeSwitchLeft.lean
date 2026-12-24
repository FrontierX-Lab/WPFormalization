import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwitchReference

/-! A traversal entering high on the left can be routed through the left reference. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}
variable {H Q B L M N D : ℕ} {d e t : Fin n}
variable {U : Type} {C : CyclicLabelledContour U} {A x w P : ℕ} {shift : ℤ}

theorem Window.cross_reference (h : Window C A shift c) (hc : C.successorGraph.Connected)
    (hh : Best c i H Q B L) (hl : Local C A c shift Q x)
    (hr : Local C (A + n) c shift N w) (hn : Q ≤ N) :
    C.successorGraph.dist (some (C.corner x)) (some (C.corner w)) + Q ≤ L + N := by
  obtain ⟨u, hu⟩ := h.right_exists (first_le_start hh.1.1)
  unfold Local at hl hr
  rw [← hh.1.2] at hl
  rw [hl.unique (h.first hh.1.1)]
  have hd := h.through hc hh.1.1 hu hh.2.1
  have hv := hu.dist hr
  rw [hh.1.2, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, abs_of_nonpos
    (by omega)] at hv
  have ht := hc.dist_triangle (u := some (C.corner (A + i.val))) (v := some (C.corner u))
    (w := some (C.corner w))
  omega

theorem Window.cross_left (h : Window C A shift c) (hc : C.successorGraph.Connected)
    (p : c.OppositeCornerPairing) (hn : n = 2 * m) (hv : Nat.card V = m + 1)
    (hh : Best c i H Q B L) (g : Traversal c l a j k)
    (ha : AtHeight c a M) (hk : AtHeight c k N)
    (hm : M ≤ H) (hN : N ≤ H) (hQ : 2 * Q ≤ H) (hM : Q ≤ M)
    (hl : Local C A c shift Q x) (hr : Local C (A + n) c shift N w) :
    C.successorGraph.dist (some (C.corner x)) (some (C.corner w)) + M ≤
      l.length + 1 + Q + B := by
  have hp := hh.2.2.2 g ha hk hm hN
  rcases le_or_gt Q N with hN' | hN'
  · have := h.cross_reference hc hh hl hr hN'
    omega
  rcases le_or_gt (2 * Q) L with hL | hL
  · have := h.cross_bottom hc hl hr
    omega
  obtain ⟨q, d, e, D, t, hd, hD, ht⟩ := hh.reference hL
  rcases le_or_gt D N with h₁ | h₁
  · have h₂ := h.cross_route hc t hh.1 hd hl hr
    rw [abs_of_nonpos (by omega)] at ht
    rw [abs_of_nonpos (by omega)] at h₂
    omega
  obtain ⟨v, hu, he⟩ := hh.pay_entry p hn hv g t ha hk hd hm hM (by omega) h₁ ht
  have h₂ := h.cross_route hc hu hh.1 hk hl hr
  rw [sub_self, abs_zero] at h₂
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
