import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeArcTrail

/-! Each upward edge uses two units of the discrepancy between the
length and the total label drop. Split at the first such edge. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {V : Type} {c : CyclicLabelledContour V} {N B : ℕ}

theorem walk_drop (γ : ℕ → Option V) (hg : ∀ i < N, c.successorGraph.Adj (γ i) (γ (i + 1))) :
    c.pointedLabel (γ 0) - c.pointedLabel (γ N) ≤ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hh := ih (fun i hi => hg i (by omega))
    have h₀ : c.Down (γ n) (γ (n + 1)) ∨ c.Down (γ (n + 1)) (γ n) := hg n (by omega)
    change c.pointedLabel (γ 0) - c.pointedLabel (γ (n + 1)) ≤ ((n + 1 : ℕ) : ℤ)
    rcases h₀ with h | h <;> have := c.down_pointedLabel h <;> omega

theorem walk_break (γ : ℕ → Option V) (hg : ∀ i < N, c.successorGraph.Adj (γ i) (γ (i + 1)))
    (hb : (N : ℤ) + c.pointedLabel (γ N) - c.pointedLabel (γ 0) ≤ B) :
    (∀ i < N, c.Down (γ i) (γ (i + 1))) ∨
      ∃ k l b : ℕ, N = k + 1 + l ∧ B = b + 2 ∧
        (∀ i < k, c.Down (γ i) (γ (i + 1))) ∧
        (l : ℤ) + c.pointedLabel (γ N) - c.pointedLabel (γ (k + 1)) ≤ b := by
  classical
  by_cases h : ∀ i < N, c.Down (γ i) (γ (i + 1))
  · exact Or.inl h
  push Not at h
  let k := Nat.find h
  have hk : k < N := (Nat.find_spec h).1
  have hr : c.Down (γ (k + 1)) (γ k) :=
    Or.resolve_left (hg k hk) (Nat.find_spec h).2
  have hp (i : ℕ) (hi : i < k) : c.Down (γ i) (γ (i + 1)) := by
    by_contra hv
    exact hi.not_ge (Nat.find_min' h ⟨hi.trans hk, hv⟩)
  have h₁ := down_height γ hp (Nat.zero_le k)
  have h₂ := c.down_pointedLabel hr
  let l := N - (k + 1)
  have he : N = k + 1 + l := by omega
  have hh := walk_drop (c := c) (N := l) (fun i => γ (k + 1 + i))
    (fun i hi => hg _ (by omega))
  rw [Nat.add_zero, ← he] at hh
  exact Or.inr ⟨k, l, B - 2, he, by omega, hp, by omega⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
