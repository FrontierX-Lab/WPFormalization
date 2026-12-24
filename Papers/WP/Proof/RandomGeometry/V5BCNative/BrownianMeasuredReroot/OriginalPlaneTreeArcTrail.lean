import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeArcEdge

/-! An arbitrary directed walk, with its first few steps removed,
lies in one contour component at a level close to its terminal label. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {V : Type} {c : CyclicLabelledContour V} {d z : ℤ} {i j M N : ℕ}

theorem linked_down (h : ¬largeRepeat c d z) (hz : 0 ≤ z) (hm : 3 * d ≤ M) (hmn : M ≤ N)
    (γ : ℕ → Option V) (h₀ : ∃ v, γ 0 = some v) (hd : ∀ k < N, c.Down (γ k) (γ (k + 1)))
    (hi : i ≤ c.size) (hj : j ≤ c.size) (hi' : γ M = some (c.corner i))
    (hj' : γ N = some (c.corner j)) : linked c (c.label (c.corner j) - z) i j := by
  obtain ⟨v, hv⟩ := h₀
  obtain ⟨A, ha, rfl⟩ := corner_index c v
  induction N, hmn using Nat.le_induction generalizing j with
  | base =>
    exact linked_repeated h ha hm γ hv hj' hd hi hj
      (Option.some.inj (hi'.symm.trans hj')) rfl
  | succ n hn ih =>
    have he := hd n (Nat.lt_succ_self n)
    rw [hj'] at he
    cases hq : γ n with
    | none => rw [hq] at he; exact False.elim he
    | some w =>
      rw [hq] at he
      have hl : c.label (c.corner j) + 1 = c.label w := c.down_pointedLabel he
      obtain ⟨a, b, ha', hb', hw, hj₁, ht⟩ := linked_edge he
      have hh := ih (j := a) (fun k hk => hd k (by omega)) ha' (by rw [hq, hw])
      rw [hw] at hh
      have hv' := linked_repeated h ha (show 3 * d ≤ (n + 1 : ℕ) by omega) γ hv hj' hd
        hb' hj hj₁ rfl
      exact (hh.mono (by omega)).trans ((ht.mono (by omega)).trans hv')

theorem down_height (γ : ℕ → Option V) (hd : ∀ k < N, c.Down (γ k) (γ (k + 1)))
    (hmn : M ≤ N) : c.pointedLabel (γ M) - c.pointedLabel (γ N) = (N : ℤ) - M := by
  induction N, hmn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have hh := ih (fun k hk => hd k (by omega))
    have := c.down_pointedLabel (hd n (by omega))
    change c.pointedLabel (γ M) - c.pointedLabel (γ (n + 1)) = ((n + 1 : ℕ) : ℤ) - M
    omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
