import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeConeArc

/-! The envelope applies to arbitrary descending graph paths. The source
corner may be any representative of the current vertex. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {V : Type} {c : CyclicLabelledContour V} {H : ℕ} {b : ℤ} {p : ℕ → ℕ}

private theorem periodic_corner (c : CyclicLabelledContour V) (i k : ℕ) :
    c.corner (i + c.size * k) = c.corner i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, c.periodic, ih]

theorem Envelope.step (h : Envelope c H b p) {k : ℕ} (hk : k < H)
    {u : ℕ} (hu : u ≤ p k) (hl : c.label (c.corner u) = c.label (c.corner 0) - k)
    {v : Option V} (hd : c.Down (some (c.corner u)) v) :
    ∃ j ≤ p (k + 1), v = some (c.corner j) ∧
      c.label (c.corner j) = c.label (c.corner 0) - (k + 1 : ℕ) := by
  have hp := h.1 k hk
  have he := (h.2 (k + 1) hk).2.1
  cases v with
  | none =>
    change c.label (c.corner u) = c.minimum at hd
    have := c.minimum_le (c.corner (p (k + 1)))
    omega
  | some v =>
    obtain ⟨i, j, hi, hj, hij, hz, hm⟩ := hd
    have hi' : c.corner (i % c.size) = c.corner u := by
      rw [← periodic_corner c _ (i / c.size), Nat.mod_add_div]
      exact hi
    have hc := (h.2 k hk.le).2.2.2 u _ hu (Nat.mod_lt i c.size_pos) hi'.symm hl
    have hi₀ : i < p (k + 1) + c.size * (i / c.size) := by
      have := Nat.mod_add_div i c.size
      omega
    have hj₀ : j ≤ p (k + 1) + c.size * (i / c.size) := by
      by_contra! hlt
      have ht := hm _ hi₀ hlt
      rw [periodic_corner] at ht
      omega
    have hv : c.corner (j - c.size * (i / c.size)) = v := by
      rw [← periodic_corner c _ (i / c.size), Nat.sub_add_cancel (by
        have := Nat.mod_add_div i c.size
        omega)]
      exact hj
    refine ⟨_, Nat.sub_le_iff_le_add.mpr hj₀, congrArg some hv.symm, ?_⟩
    rw [hv]
    omega

theorem Envelope.visits (h : Envelope c H b p) (γ : ℕ → Option V)
    (h₀ : γ 0 = some (c.corner 0)) {n : ℕ} (hn : n ≤ H)
    (hd : ∀ i < n, c.Down (γ i) (γ (i + 1))) :
    ∃ j ≤ p n, γ n = some (c.corner j) ∧
      c.label (c.corner j) = c.label (c.corner 0) - n := by
  induction n with
  | zero => exact ⟨0, Nat.zero_le _, h₀, by simp⟩
  | succ n ih =>
    obtain ⟨j, hj, he, hl⟩ := ih (by omega) (fun i hi => hd i (by omega))
    exact h.step hn hj hl (he ▸ hd n (by omega))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
