import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallSlot

/-! The portion of the path inside the chosen interval is a crossing
between its cuts. The two entry and exit successor edges certify the
lower label bounds on the omitted portions of the contour. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

variable {V U : Type} {c : CyclicLabelledContour V} {d : CyclicLabelledContour U}
  {A B E l r N : ℕ} {shift low high : ℤ} {s t : ℕ → ℕ}

private theorem edge_lower {i j : ℕ} (h : c.IsSuccessorCorner i j)
    (h₀ : low ≤ c.label (c.corner j)) {k : ℕ} (hi : i ≤ k) (hj : k ≤ j) :
    low ≤ c.label (c.corner k) := by
  rcases hj.eq_or_lt with rfl | hkj
  · exact h₀
  have h₁ : low ≤ c.label (c.corner i) := by rw [← h.2.1]; omega
  rcases hi.eq_or_lt with rfl | hik
  · exact h₁
  exact h₁.trans (h.2.2 _ hik hkj)

theorem WallSlot.slice (h : WallSlot c d A B E shift low)
    (hc : LowCrossing c E l r N low high s t)
    (hpr : ProtectedSlot A B N s t)
    (hl : l ≤ A) (hr : A + B ≤ r) (hb : 0 < B) :
    ∃ (D : ℕ) (u v : ℕ → ℕ), D + 2 ≤ N ∧
      CrossingBetweenCuts d B D (low - shift) (high - shift) u v := by
  obtain ⟨i, m, him, hm, hi, he, hmid⟩ := h.indices hc hpr hl hr hb
  let D := m - (i + 1)
  let a (j : ℕ) := i + 1 + j
  let u (j : ℕ) := s (a j) - A
  let v (j : ℕ) := t (a j) - A
  have hD : D + 2 ≤ N := by unfold D; omega
  have heq : a D = m := Nat.add_sub_of_le him
  have ha (j : ℕ) (hj : j ≤ D) : i < a j ∧ a j ≤ m := by unfold a; unfold D at hj; omega
  have hslot (j : ℕ) (hj : j ≤ D) :
      (A < s (a j) ∧ s (a j) < A + B) ∧ (A < t (a j) ∧ t (a j) < A + B) :=
    hmid _ (ha j hj).1 (ha j hj).2
  have hu (j : ℕ) (hj : j ≤ D) : A + u j = s (a j) :=
    Nat.add_sub_of_le (hslot j hj).1.1.le
  have hv (j : ℕ) (hj : j ≤ D) : A + v j = t (a j) :=
    Nat.add_sub_of_le (hslot j hj).2.1.le
  refine ⟨D, u, v, hD, ⟨le_rfl, le_rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro j hj
    have h₁ : u j ≤ B := by have := (hslot j hj).1; unfold u; omega
    have h₂ : v j ≤ B := by have := (hslot j hj).2; unfold v; omega
    obtain ⟨_, _, hst, hlo, hhi⟩ := hc.2.2.1 _ ((ha j hj).2.trans hm.le)
    have hh := h.2.1 _ h₁
    rw [hu j hj] at hh
    refine ⟨h₁, h₂, h.2.2.1 _ h₁ _ h₂ ?_, by omega, by omega⟩
    rw [hu j hj, hv j hj, hst]
  · intro j hj
    have ht := (hslot j hj.le).2
    have hs := (hslot (j + 1) hj).1
    rcases hc.2.2.2 (a j) ((ha _ hj.le).2.trans_lt hm) with h' | h'
    · exact Or.inl (h.succ ht.1.le hs.2.le h')
    exact Or.inr (h.succ hs.1.le ht.2.le h')
  · intro k hk
    have hs : A < s (i + 1) := (hslot 0 (Nat.zero_le _)).1.1
    have hu' : A + u 0 = s (i + 1) := hu _ (Nat.zero_le _)
    have ht : t i < s (i + 1) := hi.trans_lt hs
    have hj : c.IsSuccessorCorner (t i) (s (i + 1)) :=
      (hc.2.2.2 _ (show i < N by omega)).resolve_right fun h => ht.not_ge h.1.le
    have hl := edge_lower hj (hc.2.2.1 (i + 1) (by omega)).2.2.2.1
      (show t i ≤ A + k by omega) (by omega)
    have hh : s (i + 1) < A + B := (hslot 0 (Nat.zero_le _)).1.2
    have := h.2.1 k (by omega)
    omega
  intro k hk hk'
  have ht : t m < A + B := by rw [← heq]; exact (hslot D le_rfl).2.2
  have hv' : A + v D = t m := (hv D le_rfl).trans (congrArg t heq)
  have hj : c.IsSuccessorCorner (t m) (s (m + 1)) :=
    (hc.2.2.2 _ hm).resolve_right fun h => (ht.trans_le he).not_ge h.1.le
  have hl := edge_lower hj (hc.2.2.1 (m + 1) hm).2.2.2.1
    (show t m ≤ A + k by omega) (by omega)
  have := h.2.1 k hk'
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
