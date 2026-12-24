import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwitchSplice

/-! The complementary path pays for the vertical segment on the selected side. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}
variable {H Q B L M N D : ℕ} {d e t : Fin n}

theorem Best.pay_entry (h : Best c i H Q B L) (p : c.OppositeCornerPairing)
    (hn : n = 2 * m) (hv : Nat.card V = m + 1)
    (g : Traversal c l a j k) (r : Traversal c q i d e)
    (ha : AtHeight c a M) (hk : AtHeight c k N) (hd : AtHeight c e D)
    (hm : M ≤ H) (hm' : Q ≤ M) (he : D ≤ H) (hz : N < D)
    (hl : (q.length : ℤ) + 1 + |(D : ℤ) - Q| ≤ L) :
    ∃ v, Traversal c v i j k ∧ v.length + M ≤ l.length + Q + B := by
  have h₁ := h.1.2
  have h₂ := ha.2
  have h₃ := hk.2
  have h₄ := hd.2
  obtain ⟨u, v, hu, hv, hh⟩ := g.splice r p hn hv (Or.inl (by omega))
  have := h.2.2.2 hu ha hd hm he
  have := neg_le_abs ((D : ℤ) - Q)
  exact ⟨v, hv, by omega⟩

theorem Best.pay_exit (h : Best c i H Q B L) (p : c.OppositeCornerPairing)
    (hn : n = 2 * m) (hv : Nat.card V = m + 1)
    (g : Traversal c l a j k) (r : Traversal c q i d e)
    (ha : AtHeight c a M) (hk : AtHeight c k N) (hd : AtHeight c e D)
    (hm : M ≤ Q) (hQ : Q ≤ H) (he : N ≤ H) (hz : D < N)
    (hl : (q.length : ℤ) + 1 + |(D : ℤ) - Q| ≤ L) :
    ∃ u, Traversal c u a d e ∧
      (u.length : ℤ) + |(D : ℤ) - Q| + N ≤ (l.length : ℤ) + Q + B := by
  have h₁ := h.1.2
  have h₂ := ha.2
  have h₃ := hk.2
  have h₄ := hd.2
  obtain ⟨u, v, hu, hvr, hh⟩ := g.splice r p hn hv (Or.inr (by omega))
  have := h.2.2.2 hvr h.1 hk hQ he
  exact ⟨u, hu, by omega⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
