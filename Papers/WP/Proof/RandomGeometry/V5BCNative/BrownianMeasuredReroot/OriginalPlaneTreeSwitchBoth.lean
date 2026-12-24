import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwitchRight

/-! Simultaneous one-sided estimates for interior paths including a bottom exit. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}
variable {H Q B L M N D : ℕ} {d e t : Fin n}
variable {U : Type} {C : CyclicLabelledContour U} {A x w P : ℕ} {shift : ℤ}

def OneSided (C : CyclicLabelledContour U) (x w u v Q M N P B : ℕ) : Prop :=
  (Q ≤ M → C.successorGraph.dist (some (C.corner u)) (some (C.corner w)) + M ≤ P + Q + B) ∧
    (2 * Q ≤ N →
      C.successorGraph.dist (some (C.corner x)) (some (C.corner v)) + N ≤ P + Q + B)

theorem Window.cross_both (h : Window C A shift c) (hc : C.successorGraph.Connected)
    (p : c.OppositeCornerPairing) (hn : n = 2 * m) (hv : Nat.card V = m + 1)
    (hg : ReverseGrowth c H Q B) (h₀ : z c (start c) = 0)
    (hq : 0 < Q) (hQ : 2 * Q ≤ H) (hh : c.contour.minimum ≤ -2 * (H : ℤ))
    {u v : ℕ} (hl : Local C A c shift Q u) (hr : Local C (A + n) c shift Q v)
    (hl' : Local C A c shift M x) (hr' : Local C (A + n) c shift N w)
    {s t : ℕ → ℕ} (hp : Inside C A n P s t) (hx : s 0 = x)
    (ht : C.label (C.corner (t P)) = c.contour.pointedLabel none + N + 1 + shift)
    (hmin : ∀ j, t P ≤ j → j < A + n → C.label (C.corner (t P)) ≤ C.label (C.corner j))
    (hm : M ≤ H) (hN : N ≤ H) :
    OneSided C x w u v Q M N (P + 1) B := by
  subst x
  obtain ⟨l, hplain, hw, he⟩ := h.index_path hp
  have ha := h.entrance (hp.1 _ (Nat.zero_le _)).2.1 hl'
  obtain ⟨_, _, hu, h₁, _⟩ := hp.1 P le_rfl
  rcases Nat.eq_zero_or_pos N with rfl | h₂
  · refine ⟨fun _ => ?_, fun he => by omega⟩
    have hd := h.cross_bottom hc hl hr'
    have hy := hw.offset_le
    rw [offset_vertex] at hy
    have := h.index_label hu h₁
    have := ha.2
    have := le_abs_self (z c (index c A (s 0)) - z c (index c A (t P)))
    omega
  obtain ⟨k, hk, hk', hk''⟩ := h.exit hu h₁ hmin ht h₂
  obtain ⟨i, L, hi⟩ := hg.best h₀ hq (by omega) hh
  have g : Traversal c l (index c A (s 0)) (index c A (t P)) k :=
    ⟨ha.1, hk, hk', hplain, hw⟩
  rw [← he]
  exact ⟨fun he => h.cross_left hc p hn hv hi g ha hk'' hm hN hQ he hl hr',
    fun he => h.cross_right hc p hn hv hi g ha hk'' hm hN hQ he hl' hr⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
