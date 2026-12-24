import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwitchLeft

/-! A traversal entering from the right keeps its bound even for low left exits. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}
variable {H Q B L M N D : ℕ} {d e t : Fin n}
variable {U : Type} {C : CyclicLabelledContour U} {A x w P : ℕ} {shift : ℤ}

theorem Window.cross_reverse_reference (h : Window C A shift c) (hc : C.successorGraph.Connected)
    (hh : Best c i H Q B L) (hl : Local C A c shift M x)
    (hr : Local C (A + n) c shift Q w) (hm : Q ≤ M) :
    C.successorGraph.dist (some (C.corner x)) (some (C.corner w)) + Q ≤ L + M := by
  unfold Local at hl hr
  rw [← hh.1.2] at hr
  have hd := h.through hc hh.1.1 hr hh.2.1
  have hv := hl.dist (h.first hh.1.1)
  rw [hh.1.2, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, abs_of_nonneg
    (by omega)] at hv
  have ht := hc.dist_triangle (u := some (C.corner x)) (v := some (C.corner (A + i.val)))
    (w := some (C.corner w))
  omega

theorem Window.cross_right (h : Window C A shift c) (hc : C.successorGraph.Connected)
    (p : c.OppositeCornerPairing) (hn : n = 2 * m) (hv : Nat.card V = m + 1)
    (hh : Best c i H Q B L) (g : Traversal c l a j k)
    (ha : AtHeight c a M) (hk : AtHeight c k N)
    (hm : M ≤ H) (hN : N ≤ H) (hQ : 2 * Q ≤ H) (he : 2 * Q ≤ N)
    (hl : Local C A c shift M x) (hr : Local C (A + n) c shift Q w) :
    C.successorGraph.dist (some (C.corner x)) (some (C.corner w)) + N ≤
      l.length + 1 + Q + B := by
  have hp := hh.2.2.2 g ha hk hm hN
  rcases le_or_gt Q M with hm' | hm'
  · have := h.cross_reverse_reference hc hh hl hr hm'
    omega
  rcases le_or_gt (2 * Q) L with hL | hL
  · have := h.cross_bottom hc hl hr
    omega
  obtain ⟨q, d, e, D, t, hd, hD, ht⟩ := hh.reference hL
  obtain ⟨u, hu, he⟩ := hh.pay_exit p hn hv g t ha hk hd hm'.le (by omega) hN (by omega) ht
  have := h.cross_route hc hu ha hd hl hr
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
